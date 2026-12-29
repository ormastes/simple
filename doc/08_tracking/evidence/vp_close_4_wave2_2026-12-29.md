# VP-Close-4 Wave 2 Evidence (`2026-12-29`)

- Worktree: `/home/yoon/dev/wt-vp-close-4`
- Branch: `work/rel100-vp-close-4-20261229`
- Base: `09befcd46254035ddb7ac113d2cc8c6435c5899f` (`origin/release/1.0.0`)
- Environment: `linux_aarch64`
- Prebuilt seed (`simple-seed`): `sha256=92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5`
- Rebuilt debug seed (`/tmp/vp-close-4-target/debug/simple`, deleted after verification): `sha256=0bf7e4429ffc54b5464f31199ba1ad35b402749f33019d9954b44a1da1b62754`

## 1. `native_replaced_boxed_number_never_freed_2026-12-26` — HELD `verification_pending` (PR `#21932` NOT ready)

Inspected upstream PR `#21932` (`work/fix-boxed-num-rc-p1-wave5c-20261229`, head `2ad19f95927c30169c22eabfb83b7eb4b89a89bf`, NOT merged):

- **Hold review (`ormastes`, 2026-12-29T00:49:03Z)**: stale `compiler_mir` version and Carbon pack seal after PR `#21933` (`98102215cfee`) merged `compiler_mir 2.222.0` (`carbon_lib_packs.xxh3_905a278c18e5640a.csm`).
- **Staleness vs `09befcd46254`**: `config/build/carbon_lib_packs.sdn` is already at `compiler_mir 2.222.0` with `config/build/carbon_lib_packs.xxh3_87f0d620204a08a0.csm`, so PR `#21932`'s rename `4eb0aad4d7ff025d.csm -> 905a278c18e5640a.csm` is two hops stale.
- **Observer diff**: `src/runtime/runtime_alloc_observer.c` (`+2900/-2832`) is alphabetical renumbering of `SPL_HOST_SYMBOL_DECL` entries after adding the new runtime symbols; must be regenerated on rebase.
- **Bug shard `.csm`**: `doc/08_tracking/bug/db/native_replaced_boxed_number_never_freed_2026-12-26.xxh3_88f0f307f8190d30.csm` matches `09befcd46254`'s rename source (single `.csm`, clean).
- **CI checks**:
  - `Code Idiom & Structural Ratchet Gates`: `QUEUED`
  - `linux-x64-worker-context`: `QUEUED`
  - `linux-x64-locator`: `SUCCESS`
  - `publish`: `SKIPPED`
  - `mergeable`: `UNKNOWN`
- **Blockers**: PR `#21932` resolves `blk_compiler_mir_emit` and `blk_rust_runtime_parity`, leaving `blk_wave2_stage2_rebuild` (Stage-3a self-hosted compiler rebuild containing `boxed_number_rc_v1.spl` and end-to-end 20M-iteration RSS verification). Kept `status = verification_pending`.
- **Action needed before serial merge**: rebase PR `#21932` onto current `release/1.0.0`, bump `compiler_mir` to `>= 2.223.0`, regenerate `src/runtime/runtime_alloc_observer.c`, reseal a single `config/build/carbon_lib_packs.xxh3_*.csm`, and wait for the queued CI checks.
- Untouched in this branch to avoid unnecessary merge conflicts with PR `#21932`.

## 2. `seed_struct_argument_copied_when_optional_field_read_2026-12-24` — HELD `verification_pending`

Verified on `simple-seed` (`92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5`):

- `test/01_unit/compiler/mir/c12_f2_seed_mir_jit_spec.spl`: **6/6 PASS** (Cranelift JIT, `SIMPLE_JIT_SPEC_ENTRY=1`).
- `test/05_perf/memory/draw_ir_command_frame_memory_spec.spl`: **1/2 FAIL** (Cranelift JIT, `SIMPLE_JIT_SPEC_ENTRY=1`):
  - `[command-memory] kept_kb_per_frame commands_30=825 commands_120=8433` (limit `120*40=4800 KB`)
  - `[picture-memory] kept_kb_per_frame=12` (PASS)

Isolated the remaining 120-command leak in `src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl`:

- `occluders_120`: `135 KB/frame`
- `prove_120` (`_engine2d_draw_ir_prove_rect_covered_indexed`): `8389 KB/frame`
- `full_120`: `10217 KB/frame`
- Inside `_engine2d_draw_ir_prove_rect_covered_slice`:
  - `cmds[k].x.to_i64()`: `3 KB/frame` (no leak)
  - `cmds[k].? == None`: `8373 KB/frame` (line 2956; non-optional `DrawIrCommand` element passed to `lower_exists_check` / `rt_is_some`)
  - `_engine2d_draw_ir_exact_plain_bounds(cmds[k], ...)`: `11753 KB/frame` (also executes `command.? == None` in `_engine2d_draw_ir_plain_fill` at line 2905)

Kept `status = verification_pending` honestly until the `cmds[k].? == None` leak is fixed and `draw_ir_command_frame_memory_spec.spl` passes 2/2.

## 3. `seed_jit_accessor_of_result_or_own_test_method_element_reads_as_option_2026-12-24` — FIXED

- **Root cause**: Commit `ac0662b023ec` flattened `[T?]` elements in the Rust interpreter (`normalize_optional_array_element`), storing `Some(W(n: 1))` as bare `W(n: 1)` and `None` as `Value::Nil`. In `src/compiler_rust/compiler/src/interpreter_method/mod.rs`, `receiver_declared_optional` only recognized `Expr::Identifier` and `Expr::FieldAccess`, so `opt_some.last().is_some()` fell through to `W.is_some()` (`1 == 7` -> `false`).
- **Fix** (`src/compiler_rust/compiler/src/interpreter_method/mod.rs`):
  - Extracted `receiver_declared_field_type` and added `receiver_declared_array_of_optional`.
  - Extended `receiver_declared_optional` to handle `Expr::MethodCall` (`last`/`first`/`pop` 0-arg, `get`/`at` 1-arg) and `Expr::Index` over declared `[T?]` / `[Option<T>]` receivers (stripping `Type::Capability` and resolving aliases).
  - Preserves user-declared `W.is_some()` on non-optional `[W]`.
- **Verification**:
  - `cargo test -j 2 -p simple-compiler --test accessor_element_kinds_jit`: **11/11 PASS** (including `user_enum_own_unwrap_and_optional_element_array_is_some_agree`)
  - `cargo test -j 2 -p simple-compiler --test seed_cb_f64_opt_p2`: **7/7 PASS**
  - Rebuilt seed `0bf7e4429ffc54b5464f31199ba1ad35b402749f33019d9954b44a1da1b62754`:
    - `test/01_unit/bugs/seed_jit_accessor_own_test_method_repro_spec.spl`: **2/2 PASS** (interpreter), **2/2 PASS** (Cranelift JIT)
    - `test/01_unit/bugs/seed_jit_accessor_own_test_method_prevention_spec.spl`: **3/3 PASS** (interpreter), **3/3 PASS** (Cranelift JIT)
    - `test/fixtures/compiler/seed_group2/empty_accessor/own_test_methods.spl`: **IDENTICAL (rc=0)** across interpreter and Cranelift JIT
    - `test/01_unit/compiler/seed/seed_optional_array_some_element_repro_spec.spl`: **2/2 PASS** (interpreter)
    - `test/01_unit/compiler/seed/seed_optional_array_some_element_prevention_spec.spl`: **1/1 PASS** (interpreter)
    - Extra matrix (`first`/`last`/`pop`/`get`/`at`/`[0]` on `[W?]`, `[]`, `[W]`, `[Option<W?>]`): **PASS** on interpreter. (Note: in Cranelift JIT, pre-existing `a.at(1).is_some()` returns `true` for in-bounds `None`; separate from this bug.)
  - `/tmp/vp-close-4-target` removed immediately via Python `shutil.rmtree` (`100G` free on `/`).
- **Separate observation (out of scope)**: `w20b-seed-vp-sweep` noted an LLVM native miscompile for user-enum `MyBox.unwrap()` printing an address instead of `205 999`; tracked independently of this seed JIT/interpreter bug.

## 4. `stage2_native_build_codegen_worker_sigabrt_no_diagnostic_2026-11-12` — HELD `verification_pending`

- **Fixed stale unit spec**: `test/01_unit/compiler/driver_wave1/codegen_worker_sigabrt_diag_repro_spec.spl` initially failed 1/2 (`expected 2 to equal 1`, second diag `<before-first-claim>`) because Wave 4A (`56cd37f62fc5`) made keep-going (`fail_fast=false`) the default, causing a second zero-claim round in `native_file_unit_worker_loop_bounded_v1`. Added `env_set("SIMPLE_COMPILE_FAIL_FAST", "1")` inside the existing `env_snapshot()`/`env_restore()` block.
- **Verified on `simple-seed`**:
  - `test/01_unit/compiler/driver_wave1/codegen_worker_sigabrt_diag_repro_spec.spl`: **2/2 PASS**
  - `test/01_unit/compiler/driver_wave1/codegen_worker_sigabrt_diag_prevention_spec.spl`: **3/3 PASS**
- Confirmed `_driver_serial_codegen_announce_module_v1` in `src/compiler/80.driver/driver_aot_native_output.spl:4310,4409`.
- Kept `status = verification_pending` honestly: `blk_vpl4_cranelift_native_build` requires a live self-hosted compiler building `src/app/test_runner_new/main.spl` with `native-build --backend=cranelift --runtime-bundle core-c-bootstrap --entry-closure` (`--threads 2` and `--threads 1`) on `SIMPLE_FILE_WORKERS=0` (requires explicit user approval).
