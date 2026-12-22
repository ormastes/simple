# Verification-pending bug sweep, linux_x86_64, 2026-12-22

## Compilers used

| name | sha256 | built from |
|---|---|---|
| Stage 2 (self-hosted) | `96b20877db57c5a96084907d8a8d8fc883313f2768f7d812bd3c139cbb646d34` | `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73` |
| Rust seed | `30c86ffb5d5f22db8e12cb6c03720f4806a6384a9e98f1cc594b4ebde8502deb` | `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73` |

Tests, fixtures and `src/lib` were read from `f5de7b0a3bb`. The compiler source is therefore one day older than the tests.
Each check ran with its own `XDG_CACHE_HOME` under a 4 GiB `systemd-run` memory cap.
Fix presence was checked by content in the compiler source, not by commit ancestry (the history was rewritten).

Commands:

- Stage 2 spec: `<stage2> <spec>` (Stage 2 has no `test` command; it answers `CORE-E-OPTIONAL-TOOL`). Seed spec: `<seed> run <spec>`. Specs that start a child compiler had `SIMPLE_BINARY=<seed>`.
- Self-hosted native: `<stage2> native-build --entry <src> --entry-closure --backend llvm -o <bin>`, then run the binary.
- Seed Cranelift native: `SIMPLE_NATIVE_BUILD_RUST=1 <seed> native-build --entry <src> --entry-closure --backend cranelift -o <bin>`, then run. The object files carry the per-function `.text.subsection` layout; an LLVM build of the same source does not.

## Closed

| bug | what ran | result |
|---|---|---|
| `stage2_interp_field_receiver_push_aliases_2026-12-13` | stage2 interpreter: interpreter_push_value_semantics_spec.spl 13/13 PASS run directly by Stage 2<br>stage2 interpreter: interpreter_push_result_alias_direct_spec.spl 13/13 PASS run directly by Stage 2 | live probe on Stage 2: e=[1, 2] box=[1, 2, 3] |
| `stage2_interp_mut_param_push_aliases_caller_2026-12-13` | stage2 interpreter: interpreter_push_value_semantics_spec.spl 13/13 PASS run directly by Stage 2<br>stage2 interpreter: interpreter_mut_param_push_transfer_direct_spec.spl 9/9 PASS run directly by Stage 2 | live probe on Stage 2: alias=[1, 2] a=[1, 2, 5] |
| `stage2_interp_mut_param_rebind_push_mutates_source_2026-12-13` | stage2 interpreter: interpreter_mut_param_push_transfer_stage2_direct_spec.spl 10/10 PASS run directly by Stage 2<br>stage2 interpreter: interpreter_push_value_semantics_spec.spl 13/13 PASS run directly by Stage 2 | live probe on Stage 2: q=[7, 8] p=[7, 8, 9] |
| `stage2_result_equality_always_false_2026-12-15` | stage2 interpreter: interpreter_result_equality_direct_spec.spl 3/3 PASS run directly by Stage 2 (was 1/3 before the fix)<br>seed interpreter: interpreter_result_equality_spec.spl 5/5 PASS | the direct spec was 1 passed 2 failed on the pre-fix Stage 2 e0db2cc5 |
| `stage2_spec_closure_module_global_write_lost_2026-12-15` | stage2 interpreter: interpreter_script_module_global_direct_spec.spl 2/2 PASS run directly by Stage 2 (was 0/2 before the fix)<br>seed interpreter: interpreter_script_module_global_spec.spl 9/9 PASS | the direct spec was 0 passed 2 failed on the pre-fix Stage 2 e0db2cc5 |
| `backend_interp_free_me_fn_self_not_copied_back_2026-12-14` | stage2 interpreter: interpreter_free_me_receiver_copyback_direct_spec.spl 3/3 PASS run directly by Stage 2<br>stage2 interpreter: interpreter_free_me_receiver_positional_direct_spec.spl 4/4 PASS run directly by Stage 2 | section G shape on Stage 2 prints r4=1 n=1 cfgx=9 (the defect printed n=0 cfgx=0) |
| `BUG-CAPTURED-F64-LAMBDA-TO-INT-JIT-CRANELIFT-20261209` | seed aot: capture -7, capture_cast -7<br>seed jit: jit_captured_f64_lambda_to_int_spec.spl 2/2 and jit_captured_f64_lambda_cast_family_spec.spl 7/7 PASS executed on cranelift-jit | Cranelift AOT (SIMPLE_NATIVE_BUILD_RUST=1 seed native-build --backend cranelift; object has the per-function .text.subsection layout the LLVM build of the same source lacks): capture -7, capture_cast -7 |
| `BUG-CRANELIFT-TRAIT-F32-ARG-WRONG-20261209` | seed aot: 4.5 2.8125<br>seed jit: jit_trait_f32_arg_spec.spl 2/2 and jit_trait_f32_arg_family_spec.spl 5/5 PASS executed on cranelift-jit | Cranelift AOT (SIMPLE_NATIVE_BUILD_RUST=1 seed native-build --backend cranelift; object has the per-function .text.subsection layout the LLVM build of the same source lacks): 4.5 2.8125 (the defect printed 1.25) |
| `named_default_tail_argument_misbind_2026_11_14` | stage2 native: named_default_slot_binding_repro.spl native-build --backend llvm BUILD_EXIT=0 RUN_EXIT=0<br>seed interpreter: named_default_earlier_param_scope_spec.spl 8/8 PASS<br>seed interpreter: named_default_builtin_none_spec.spl 14/14 PASS | all 83 lines 9cc907f4cd1 added to switch_operators_calls.spl are present in the Stage 2 source; the only later change to that file up to 0a0c1ef6725 is an 8-line memo of is_class_erased_container_owner_v1 in struct construction (erased_owner_state), which does not touch argument binding |
| `source_change_inferred_return_field_layout_2026_10_11` | stage2 native: SOURCE_CONTRACT_RETURN_INFERRED_OK, 16 SOURCE_CONTRACT_CASE_PASS, SOURCE_CONTRACT_RESULTS_PASS_16, exit 0<br>seed interpreter: contracts_v1_spec.spl 5/5, n88b_native_workaround_shapes_spec.spl 8/8 PASS | this is the native re-qualification the 2026-11-04 note asked for |
| `convnodes_retained_file_result_tuple_u64_2026_10_25` | stage2 native: b05_b3.spl PASS resulttuple: Result<(u64, [u8]), text> builds and runs, exit 0<br>seed interpreter: result_tuple_slot_metadata_spec.spl 4/4, result_tuple_unwrap_spec.spl 25/25 PASS | no @workaround naming this bug remains in src |

Notes on these closures:

- The three push-alias bugs had no classification, scope selectors or acceptance rows. This sweep added them, so the criteria were written by the same session that ran them.
- Acceptance criteria were also added for the Stage 2 equality, module-global, free-me, source_change and convnodes bugs, for the same reason.
- Satisfied blocker rows ("needs a rebuilt Stage 2" and similar) were removed.
- `tracking close bug <id> --dry-run` returned an `allowed_*` verdict for all 11, run against a copy of the changed shards. The full database cannot be loaded by that command today: it stops at `seed_mir_synthetic_local_missing_params_offset_2026-12-18.sdn: columns of bug_acceptance differ from the legacy table`.
- `interpreter_result_equality_direct_spec.spl` (3/3) and `interpreter_script_module_global_direct_spec.spl` (2/2) carried the in-development tag, under which a failure does not turn a suite run red. Both passed on Stage 2 and the seed with the tag, the runner asked for its removal (`IN-DEVELOPMENT UNEXPECTED PASS`), and the tags were removed. They pass again on both without it, and in a two-file `<seed> test <directory>` run (5/5).
- TODO 1459 is closed with the free-me bug. Its criteria named the routes `stage2_interp` and `seed_interp`, which had no selector group; the two groups were added.

## Already closed on the release branch

`BUG-CRANELIFT-F32-ENUM-PAYLOAD-ZERO-20261210` and `jit_comprehension_fallback_interprets_whole_program_2026-11-06` were closed by lane-vp-3 while this branch was in review. That closure is kept; this host adds an independent run:

- F32 enum: seed Cranelift native prints `1.25 0.5`; the two strict-JIT specs pass 4/4 and 6/6.
- Comprehensions, executed on the JIT: `dict_comprehension_repro_spec.spl` 2/2 with `SIMPLE_JIT_STRICT=1`; `jit_list_comprehension_spec.spl` 3/3 and `jit_dict_comprehension_import_spec.spl` 2/2, whose child programs must report `backend=jit`.
- Comprehensions, imported through two levels: `main` imports `middle` (dict comprehension), which imports `inner` (list comprehension). `SIMPLE_JIT_STRICT=1 <seed> run --mode=jit main.spl` prints `jit=true total=18`; `--mode=interpreter` prints `jit=false total=18`. The `jit` value is `rt_is_jit_runtime()` read in `main`.
- `dict_comprehension_prevention_spec.spl` 2/2 only searches Rust source text. An earlier version of this document counted its two cases as strict-JIT executions; they are not.

## Returned to open

| bug | what still fails |
|---|---|
| `BUG-NATIVE-RESULT-CHAR-UNWRAP-20261017` | val c: char = mk(1).unwrap() on Result<char, text> now builds, but the value is wrong at run time: interpolating c prints char= with nothing after it, c == 'A' ends in SIGSEGV (exit 139), and match Ok(c) also prints an empty value. A plain char local prints A. The Char arm of lower_result_unwrap_core is in the compiler source used, so this is a remaining payload decode defect. |
| `native_trait_typed_return_receiver_unresolved_2026-08-09` | the recorded fixture test/fixtures/native_trait_receiver_resolution/main.spl now builds and prints all four shapes correctly, including ret C. The gate probe probe_trait_typed_receiver_dispatch.spl still ends in SIGSEGV (exit 139) at shape_e_array_element; a minimal arr: [Greeter] then arr[0].greet(..) program crashes the same way. Remaining scope: method dispatch on a trait-typed array element. |
| `native_primitive_to_i64_ufcs_collision_2026-07-24` | native-build of the reproducer test/03_system/native/primitive_to_i64_collision.spl still fails: by default with E-CHAR-INT-CONTEXT at 51:21 (the fixture calls to_i64 on a char, which is now forbidden), and with SIMPLE_CHAR_INT_CONTEXT=warn with MIR unresolved method call: unwrap_or. The original UFCS collision is therefore not reached natively. |
| `iterator_protocol_traits_missing_from_src_lib_2026_12_11` | iterator_assoc_item_projection.spl and iterator_assoc_item_bound.spl build and print 42, but iterator_assoc_item_mismatch.spl also builds and runs with exit 0 where it must be rejected at compile time. Same result as simple-p4 on 2026-12-18. Tracked by TODO 1225. |
| `native_untyped_return_fn_drops_tail_value_2026-09-13` | the reproducer in the bug document is right on the seed Cranelift native lane (untyped val=[7] len=1) but wrong on the self-hosted LLVM native lane: untyped val=[7] len=0, typed len=1. An untyped scalar return is right (dbl=42). Remaining scope: len() on an array returned by a function with no declared return type. |
| `option_narrow_trait_field_assign_empty_owner_2026-11-29` | option_narrow_trait_field_native_spec.spl with SIMPLE_SPEC_COMPILER set to Stage 2 gives 6 passed, 1 failed. The guarded shapes work; option_narrow_var_trait_field_none_traps.spl must be rejected with E-OPTION-UNGUARDED-ASSIGN but builds with exit 0 and the program ends in SIGSEGV (exit 139). |
| `selfhosted_llvm_int_pow_undeclared_simple_pow_2026-12-22` (new) | any integer `**` in a self-hosted LLVM native build: `use of undefined value '@__simple_pow'` |
| `stage2_interp_free_fn_same_name_as_method_calls_method_2026-12-22` (new) | a free function call runs a method with the same name in the Stage 2 interpreter; the seed prints `[1, 2, 5]` |

## Still verification_pending

| bug | why |
|---|---|
| `os_crypto_native_failures_2026_10_31` | Linux x86_64 passes: `native_os_crypto_kat` 20/20 vectors, `KAT FAILURES 0`, exit 0 on the self-hosted LLVM lane (build 694 s). The original report shows `lld-link` errors, so it came from Windows, and Windows is untested. TODO 1590 tracks that run. |
| `stage2_interp_push_aliases_shared_array_2026-12-13` | On Stage 2: live probe b=[1, 2, 3] c=[1, 2, 3, 5], interpreter_push_value_semantics_spec.spl 13/13, interpreter_push_result_alias_direct_spec.spl 13/13, interpreter_frame_scope_push_alias_direct_spec.spl 8/8 PASS. The other required check, interpreter_backend_walker_slice1_spec.spl, was killed at the 4G memory cap (exit 143) before any case ran, so TODO 1232 is not satisfied. |
| `stage2_run_lane_unbound_rt_dict_contains_2026-12-15` | A script calling rt_dict_contains with a present and an absent key prints contains=10 on Stage 2 (bound and correct). interpreter_dict_contains_spec.spl was killed at the 4G memory cap (exit 143) before any case ran. |
| `selfhost_plain_fn_receiver_not_value_copy_2026-12-15` | selfhost_plain_fn_receiver_reproducer_spec.spl 1/1 PASS on Stage 2; selfhost_plain_fn_receiver_prevention_spec.spl was killed at the 4G memory cap (exit 143) before any case ran. |
| `stage2_interpreted_script_get_args_empty_2026-12-09` | A script run by Stage 2 with arguments one two reports ARGC 3 and all three values, the same as the seed, and script_argv_seed_parity_spec.spl is 4/4 PASS on Stage 2. Only the separate prevention spec that the bug document lists as missing blocks closure. |
| `optional_text_unwrap_truncates_at_nul_2026-10-25` | Native LLVM probe on a 5-byte file ab NUL cd read into text?: the unwrap operator, match Some, if val, unwrap() and ?? all give length 5; optional_text_unwrap_nul_spec.spl 3/3 PASS and no @workaround naming this bug remains. Only a distinct second spec blocks closure. |
| `native_const_type_void_unit_tail_if_join_2026-11-13` | native-build --backend llvm of test/fixtures/native_const_void_join/main.spl now builds and runs with exit 0 (it failed on 2026-12-19). mir_lowering_stmts.spl, the owner file, changed after this compiler was built, so the run must be repeated on a newer Stage 2 before the recorded fail receipt can be superseded. |

## Not established

- Three spec runs (walker slice 1, dict contains, plain-fn receiver prevention) were killed with exit 143 at the 4 GiB cap before any case ran; they say nothing about the bugs.
- Stage 2 refuses `--backend cranelift` on this host as unqualified, so no self-hosted Cranelift result exists.
- `test/fixtures/devhub/native_bug_workaround_registration/main.spl`: the native build stopped with `SCV-E-ADMISSION: inventory-generation-invalid`, probably because files were added to the worktree during the build.
- The token interner and caret host native builds were stopped by this session after more than 10 minutes without a result.
- Nothing was run on macOS, Windows, a board, a GPU or an OS guest.
