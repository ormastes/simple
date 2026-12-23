# Bug rows of the groups "seed / CI", "other platform" and "other components"

2026-12-23, linux_aarch64. Seed: sha256 21c05364c2482bf9 (source b386ec97518 plus the format spec change).
Self-hosted: rc.78 Stage 2, sha256 73715301, built from 780272508af. Every run had a limit of 4 GB.

## seed_nested_call_rfind_missing_2026-11-15: closed

270aab461f0 fixed the seed on 2026-11-26. 8e96296d9e6, which the record and the commit message of c4ad9ddd17f
name, is only the failing spec. c4ad9ddd17f removes the workaround from `lint_star_import.spl`. After it:
`star_import_fix_edit_spec.spl` 8 of 8 and `wa_src_lane3_workarounds_spec.spl` 7 of 7. Item 5 of the second spec
now expects the chained call.

The record kept the workaround for frozen Stage 1 seeds. There are none: `bootstrap-from-scratch.sh` builds the
seed from the same tree, refuses one with another input fingerprint (line 4149), and runs it with
`SIMPLE_NATIVE_BUILD_RUST=1` (line 5419), so the seed interprets no Simple lint code in the build. An older seed
can only be given by hand (`SIMPLE_ALLOW_STALE_RUST_SEED=1`, `phase1.sh --seed-bundle`).

## bootstrap_portability_stale_owner_contracts_2026_10_12: stays open

`check-bootstrap-portability.shs`: "Bootstrap portability contract PASS", exit code 0. The owner contract test
had drifted itself: it removed `MirLowering.new_for_target`, which the driver no longer calls. 5adb4b76b39
corrects it and adds a spec that runs it (1 of 1).

Missing:
- A second spec about source owners. `bootstrap_portability_contract_spec.spl` belongs to another row and tests
  Stage 3 settings.
- A run on macOS.
- A run on Windows. The record names a `FileNotFoundError` there: the Python code in the test opens an MSYS path
  (`/c/dev/...`). That is a fault of the test, and it gives no verdict about the contract. Not checked on Windows.

## checked_in_seed_stale_vs_release_miscompiles_aot_2026-11-06: stays open

The binary of the record is no longer in git, and git has no other `simple` binary. The record asks for a new
seed or for a check of the seed's age in every script that produces AOT output. Four check scripts had that
check. ab2e308ed2e adds it to two guest probe scripts.

The check itself was wrong in both directions, and is corrected in `scripts/check/lib/seed-freshness.shs`:
- It refused a seed after a change in `src/compiler`. The build scripts of the seed do not read that directory; the
  seed reads Simple source when it runs. `src/compiler` was in the list without a reason in the file.
- It did not compare `src/runtime`, although `src/compiler_rust/runtime/build.rs` compiles the C files there into the
  seed. So a seed with an old C runtime passed.
- It refused a seed from a sibling worktree. Now it compares the source and not the ancestry.

The script has 13 fixtures. Three of the new ones fail with the old check. Limit: a seed built from uncommitted
source reports the commit below it, and the check cannot see that.

Missing:
- 37 more scripts name a local seed and call `native-build` without the check. `aot_scripts_require_fresh_seed_spec.spl`
  lists them and refuses a new one. They were not read one by one, and some may only scan with the seed.
- An answer to the Windows note of 2026-12-18: `bin/simple.exe` of 2026-11-17 still fails. That needs a run on
  Windows with a seed built from release.
- `driver/build.rs` watches `HEAD` and `packed-refs`, not the branch file. After a commit, a rebuild can keep the old
  commit in the seed. The message of the check names the workaround. The correction needs a cargo build.

## BUG-INT-POW-NEGATIVE-EXPONENT-LANES-DIFFER-20261209: fixed in source, still open

1a6cf208ea0. The self-hosted Cranelift adapter, run by the seed: `7 ** -1` gave 0 before; now it prints
"negative exponent not supported for integers" and exits 1. `cranelift_int_pow_negative_exponent_spec.spl` 4 of 4.
It covers the exponents -1, the i64 minimum and -1 at run time (all stop), and 0, 0 and 5 at run time, and the u64
exponents 2^63 and max (all give a value). `cranelift_aot_call_abi_refusal_spec.spl` 6 of 6,
`cranelift_aot_module_codegen_error_spec.spl` 11 of 11.

The first version of the fixture did not pass rc.78: `MirFunction` was built without `gpu_target`,
`gpu_backend_order`, `unroll_factor`, `pipeline_ii` and `memory_banks` (5 E_ATTR_REQUIRED_UNINIT). Now rc.78 reports
0 errors for the fixture. It did not run the fixture: the 589 modules it needs do not fit in 4 GB, and the run was
killed in the HIR phase. So the values above are proven with the seed only.

14 other specs of the Cranelift adapter had the same omission and are corrected. 314 of the 419 `MirFunction`
constructors in `test/` still have it; see specs_build_mirfunction_without_required_fields_2026-12-23.

The rule "does this target link the hosted runtime" is written twice, and a new target has to be added to both:
`int_pow_stop_symbol` in `_MirToLlvm/core_codegen.spl` (the OS name starts with a hosted OS) and
`cranelift_links_hosted_runtime` in `cranelift_codegen_adapter.spl` (the triple contains one; an empty triple is the
host; bare metal is not hosted). They are not shared, because one gets an OS name and the other a triple.

Missing: a native run from a self-hosted compiler that contains the change.

## rc.78 cannot build a spec file natively

A `*_spec.spl` with `std.spec` stops in `native-build`: "cannot materialize lambda for its declared function slot" for
every block given to `describe` and `it`, and "unresolved method call: to_equal". So a native claim needs a plain
program. A spec can build and run one with the compiler in `SIMPLE_NATIVE_COMPILER`.

## gzip_untyped_reader_byte_array_text_dispatch_2026_10_21: closed

The interpreter was always right, so the defect needs a native check. `erased_byte_reader_native_spec.spl` passes 1/1
with rc.78 (LLVM): bytes 139 and 255, nil -1, text 139, integer 139. `erased_element_to_int_dispatch_spec.spl` checks
the lowering and passes 13/13 on the seed.

## phase2_runner_empty_limit_classification_2026_10_28: closed

`result_tuple_match_native_spec.spl` passes 1/1 with rc.78 (LLVM). It has the two original shapes, `case Ok((run,
path))` with assigning and with returning arms. `check-native-scoped-result.shs` passes nine cases with a fixture
built by rc.78. `result_tuple_record_text_spec.spl` checks the lowering and passes 1/1 on the seed. No Windows
run was made; the record says why the failure of 2026-11-07 there is not part of the condition.

## single_run_all_body_skips_reported_failed_2026-12-23: closed

The review of 295bd9d6f3c before its landing (PR #19843) confirmed the class `common` and the repair.

Rust seed 21c05364c248, linux aarch64, commit 414491e07c832f7f85576e2d8c55f4ce42b80a4e:

- `body_skipped_single_run_spec.spl`: 3/3, on the code before the fix 1/3
- `body_skipped_daemon_result_spec.spl`: 3/3, on the code before the fix 2/3

Both check that a file with nothing executed and nothing skipped still fails.

## native_default_link_misses_core_c_functions_2026-12-23: open

`rt_process_exists` is repaired (6916e02fecf). `process_exists_native_spec.spl` with SIMPLE_NATIVE_COMPILER set to rc.78:
1/1; with the change of `src/runtime` taken back 0/1, because the build ends at the link. The other 181 functions wait
for a design decision; the record counts them by file.

## Rows that stay open, with the missing step

- `stage2_nvfs_posix_driver_dbfs_namespace_and_lambda_slot_mir_2026-12-17`: the native build with rc.78 (LLVM, core-C
  bundle, 2026 s) links and runs, 20 of 20 checks. Missing: the Stage 4 matrix that the blocker names.
- `pure_simple_interpreter_has_no_rt_vulkan_binding_2026-12-11`: rc.78 finds and starts a software Vulkan device.
  Missing: a buffer written and read back in the self-hosted interpreter.
- `seed_array_option_local_memory_growth_2026-12-11`: a returned wide or list Option still grows under the seed JIT, and
  all three kinds of Option in a seed native build. Numbers in the row.
- `a174_aggregate_receiver_provenance_2026_10_16`: a program with the real `SdnDatabase` is right natively (rc.78,
  core-C bundle, 1504 s). The two specs that the row names contain their own `SdnDatabase` and never reach the repaired
  line. Missing: a native spec that uses the real class.

## Later on 2026-12-23

- `a174_aggregate_receiver_provenance_2026_10_16`: closed. `database_core_native_spec` (seed runner, compiler rc.78) 1/1,
  `sdn_unstorable_cell_spec` (seed) 15/15.
- `pure_simple_interpreter_has_no_rt_vulkan_binding_2026-12-11`: held. `interpreter_vulkan_buffer_self_hosted_spec` 1/1.
  `interpreter_vulkan_abi_spec` stops on rc.78 at the unbound extern `rt_ptr_read_u8`;
  `vulkan_pure_interpreter_init_prevention_spec` was killed at the 4 GB limit.
- `2026-10-30_summary_store_byte_paging_spec_timeout_after_value_q_fix`: held. The native build did not finish in 2700 s.
