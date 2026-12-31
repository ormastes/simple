# Admitted Stage-2 Pure-Simple Verification & Closure Evidence — Wave 1 (2026-12-31)

## Authority Stage-2 Pure-Simple Binary

- **Platform:** `x86_64-unknown-linux-gnu`
- **Source SHA:** `450cc20116537d07f5683d6488f7f8ab20a372ca` (on `release/1.0.0`, includes Lanes 1–9 & 11)
- **Candidate Binary:** `stage2/x86_64-unknown-linux-gnu/simple` (`2054 compiled, 0 failed`, LLVM + Cranelift backends via `kernel_llvm_cranelift`)
- **Candidate SHA-256:** `0ba51e2803ca0d654b31082a58c9676cb98aa53b1ef736ba6bec8502e89ec783`
- **Provenance Receipt:** `stage2-provenance: pure-simple` (`sha256=e5fac86a6d10740d771e3e3fb4d6ba57b2680f2f968e97a32860aca656b6cd50`, `admission_receipt_sha256=871e3a9aeeec655cc4633cd9e2f1013656b32a287bee0b1ea92ebf82cf248def`)
- **Sanity Receipt:** `stage2-sanity: pass` (`sha256=734e842204dfed5c712e6d65b786eb5cd4d1f1bdb676be28e11045df666c037c`; tombstone check: `PASS — 1 binary(ies) checked, 0 tombstone reference(s)`)

## Verified Stage-2 Closures (18 Bugs Closed)

| # | Bug ID | Stage-2 Verification Command / Probe | Observed Result |
|---|--------|--------------------------------------|-----------------|
| 1 | `native_join_accepts_dict_get_option_2026-12-24` | `$S2 native-build --backend llvm` valid `[d.get("a") ?? "x", "world"].join(",")` + invalid `[d.get("a"), "world"].join(",")` | Valid printed `hello,world` (`rc=0`); invalid refused with `MIR lowering error: E-JOIN-NON-TEXT: join takes text elements only and this list holds optional elements` |
| 2 | `array_find_over_optional_elements_refused_2026-12-24` | `$S2 native-build --backend llvm` `[i64?]` `.find(\x: x.is_some())` | Printed `found:7` (`rc=0`) |
| 3 | `native_u8_array_hof_refused_2026-12-23` | `$S2 native-build --backend llvm` `[u8]` `.sum()`, `.enumerate()`, `.zip()` | Printed `sum=60 enum=3 zip=3` (`rc=0`) |
| 4 | `native_f64_pow_method_unresolved_2026-12-30` | `$S2 native-build --backend llvm` `f64.pow(3.0)`, `exp()`, `sin()` | Printed `8.0 true true` (`rc=0`) |
| 5 | `native_pass_in_unit_function_typed_optional_2026-12-30` | `$S2 native-build --backend llvm` `me f(t: text) -> (): if t == "a": pass else: self.x = 1` + `me g() -> (): pass` | Printed `x=1` (`rc=0`) |
| 6 | `native_u64_above_i63_into_untyped_parameter_prints_signed_2026-12-25` | `$S2 native-build --backend llvm` `10000000000000000000u64` and `18446744073709551615u64` directly into untyped param and via `fn(u64) -> text` | Printed `10000000000000000000` (`rc=0`) and `18446744073709551615` x2 (`rc=0`) |
| 7 | `selfhosted_int_pow_negative_exponent_answers_zero_2026-12-22` | `$S2 native-build --backend llvm` runtime `2 ** -1` + `test/fixtures/compiler/mir_integer_pow_abi_native.spl` | Runtime reported `error: semantic: invalid operation: negative exponent not supported for integers` (`rc=1`); fixture printed `mir_integer_pow_abi_native=PASS integer=10 negative=2 float=6 controls=2` (`rc=0`) |
| 8 | `interp_failing_val_initializer_runs_twice_2026-12-23` | `$S2 run` forward-referenced module `val` initializer probe | Printed `shout_once` exactly once and `res=1:41` (`rc=0`) |
| 9 | `extern_untyped_parameter_receives_tagged_word_2026-12-24` | `$S2 native-build --backend llvm` imported `extern fn labs(x) -> i64` called with `-42` | Printed `labs=42` (`rc=0`) |
| 10 | `hir_drops_declared_array_length_2026-12-23` | `$S2 native-build --backend llvm` valid `[i64; 3]` + invalid `a.push(40)` | Valid printed `len=3 a1=20` (`rc=0`); invalid refused with `HIR lowering error ...: cannot call 'push' on fixed-size array of length 3` |
| 11 | `selfhosted_nested_fn_self_call_unresolved_2026-12-22` | `$S2 native-build --backend llvm` nested recursive `fact(5)` + `$S2 run` `PersistentSortedMap.of_ints()` `min_entry()[0]` / `max_entry()[0]` | Printed `fact5=120` (`rc=0`) and `min=1:one max=9:nine` (`rc=0`) |
| 12 | `field_advice_refused_with_archived_mir_or_flat_bootstrap_2026-12-24` | `$S2 native-build --backend llvm` `on pc{ get(* Box.val_num) }` under `SIMPLE_BOOTSTRAP=1` and default full-inventory | `SIMPLE_BOOTSTRAP=1` built and ran `x=7 hits=0` (`rc=0`, zero `E-AOP-FIELD-*`); default full-inventory built, wove, and ran `x=7 hits=1` (`rc=0`) |
| 13 | `declared_type_faults_in_predicate_and_lossless_patch_2026-12-31` | `$S2 check` on program importing `compiler.common.predicate` and `std.common.sdn.lossless_patch_v1` | Type check reported `OK` with 0 errors |
| 14 | `engine_physics_joints3d_unusable_with_gen2_world3d_2026-12-31` | `$S2 native-build --backend llvm` `PhysicsWorld3D` compound pendulum hinge joint | Printed `hinge=0 fastest_ok=true` (`rc=0`) |
| 15 | `smoke_test_runner_clock_import_unresolved_2026-12-31` | `$S2 check` on `src/lib/{nogc_sync_mut,nogc_async_mut,gc_async_mut}/src/testing/deployment.spl` | Type check reported `OK` across all 3 library families (0 unresolved `time` errors) |
| 16 | `jit_interpreter_keys_compiled_code_by_bare_name_2026-12-22` | `SIMPLE_EXECUTION_MODE=jit $S2 run` and `$S2 native-build --backend llvm` two modules defining identical bare method name `compute()` | Printed `a=15 b=205` (`rc=0`) in both JIT and native modes |
| 17 | `parser_nested_block_do_import_typed_var_gaps_2026_11_07` | `$S2 native-build --backend llvm` `do:` block + contextual `new[1]` inside `do:`; negative probes `var new: [i64]`, `use provider.{items as new}`, `use provider.{new}` | Positive printed `do=42` and `new_do=42` (`rc=0`); negative probes refused with exact parser diagnostics (`a dynamic array needs an initial value`, `an import cannot be renamed to 'new'`, `an import cannot bind 'new'`) |
| 18 | `private_function_replaces_missing_explicit_import_2026-12-30` | `$S2 native-build --backend llvm` missing explicit import beside unrelated private fn + `$S2 check` `use std.spec.{fail}` | Missing explicit import refused (`failed_modules=1`, did not bind unrelated private fn); `use std.spec.{fail}` type-checked with 0 errors (`rc=0`) |

## Stage-2 Progress Receipt Recorded (Honestly Held `verification_pending` for `stage=stage4`)

- **`todo751_qualify_full_native_crossmodule_result_u8_2026-12-31`:** Admitted Stage-2 (`kernel_llvm_cranelift`, `0ba51e28...`) passed `test/fixtures/native_crossmodule_result_u8/main.spl` on BOTH `--backend llvm` (`sha256=6c6669fc...`, `result-u8-ok`, `rc=0`) AND `--backend cranelift` (`sha256=4dbaf82e...`, `result-u8-ok`, `rc=0`), plus `negative_float_literal_parser_utils_spec.spl` 7/7 PASS (`doc/08_tracking/evidence/stage2_todo_vp_close_2026-12-31.md`). Historic 2026-12-18 phase3b `fail` receipt superseded to `stale`; status remains honestly `verification_pending` strictly because `bug_scope_selectors` requires `stage=stage4`.
