# Release 1.0.0 Wave-7 Lane A — P1 `native_bounded_generic_function_value_crash_2026-12-31` Diagnosis, MIR Adapter Thunk Repair & Native LLVM Verification (`2026-12-31`)

## 1. Execution Provenance & Isolation

- **Wave / Lane:** Wave-7 Lane A (`Carbon Bounded-Generic FnVal Engineer`)
- **Target Bug:** P1 open bug **`native_bounded_generic_function_value_crash_2026-12-31`** (`doc/08_tracking/bug/native_bounded_generic_function_value_crash_2026-12-31.md`)
- **Worktree:** `/home/yoon/dev/wt-rel100-w7-bounded-fnval`
- **Branch:** `work/rel100-w7-bounded-fnval-20261231`
- **Base Commit:** `b659cc4181b8a1522cb51cd67fef1a652a454379`
- **Host / Environment ID:** `linux_aarch64_gb10` (`aarch64-unknown-linux-gnu`)
- **Stage-2 LLVM Native Compiler (`S2`, AOT `native-build --backend llvm`):**
  - **Path:** `/home/yoon/.cache/vp-close-20261230/stage2-d867c20b/stage2/bin/simple`
  - **SHA-256:** `642091746b1edb2f6d1ff13ebd54a478964b96499d0981b7b0e73edda1456563`
- **Rust Bootstrap Seed (`SEED`, `--mode=interpreter` driving live worktree `MirLowering` -> `MirToLlvm` -> `clang` AOT native runs):**
  - **Path:** `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple`
  - **SHA-256:** `60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`
- **Hard-Constraint Compliance:**
  - `/home/yoon/dev/simple`, `doc/08_tracking/todo/todo_db.sdn`, `doc/08_tracking/bug/db/*.sdn`, `config/build/carbon_lib_packs.sdn`, `/home/yoon/.cache/vp-close-20261230/cargo-target`, `src/compiler/50.mir/_MirLowering/module_lowering.spl`, and `src/compiler/50.mir/mir_lowering_types.spl` untouched (`0` conflicts with peer PR `#22741`).
  - Zero phased or sharded builds (`SIMPLE_FILE_WORKERS=1`, `--threads 1`).
  - `GH_TOKEN` / `GITHUB_TOKEN` untouched; no push or PR opened.
  - All temporary build artifacts and `$WT/build` directories measured and cleaned (`0 B` retained).

---

## 2. Step 1 — Native LLVM RED Reproduction

### 2.1 Stage-2 LLVM (`S2`, `642091746b1e...`) Live AOT Reproduction

Built four single/multi-module fixtures with `S2 native-build --backend llvm --runtime-owner c --runtime-bundle core-c-bootstrap --mode one-binary --threads 1`:

| Case | Shape | Build Exit | Run Exit | Runtime Output | Verdict (Pre-Fix) |
|---|---|---:|---:|---|---|
| `same_mod_bounded` | `fn k<T: Area>(x: T) -> f64` stored in `val f: fn(Sq) -> f64 = k`, `f(Sq(w: 3.5))` | `0` | `139` | `[simple-runtime] Fatal: SIGSEGV at address (nil) (si_code=1: address not mapped — wild/null pointer)` | **RED (Crash)** |
| `imported_bounded` | `use own.{Sq, k}`, `val f: fn(Sq) -> f64 = k`, `f(Sq(w: 3.5))` | `0` | `139` | `[simple-runtime] Fatal: SIGSEGV at address (nil) (si_code=1: address not mapped — wild/null pointer)` | **RED (Crash)** |
| `same_mod_trait_param` | `fn m(x: Area) -> f64` stored in `val f: fn(Sq) -> f64 = m`, `f(Sq(w: 3.5))` | `0` | `139` | `[simple-runtime] Fatal: SIGSEGV at address (nil) (si_code=1: address not mapped — wild/null pointer)` | **RED (Crash)** |
| `same_mod_id_bounded` | `fn k<T: Area>(x: T) -> T: x` stored in `val f: fn(Sq) -> Sq = k`, `f(Sq(w: 3.5)).area()` | `0` | `0` | `12.25` | **GREEN (Preserved)** |

### 2.2 Pre-Fix Spec Run (`native_bounded_generic_function_value_repro_spec.spl`)

Running `test/01_unit/compiler/mir/native_bounded_generic_function_value_repro_spec.spl` via `SEED --mode=interpreter` (compiling worktree MIR -> LLVM IR -> native executable via `clang`) before applying the MIR fix reproduced the exact **RED** failure:
- `SPEC FILE VERDICT: ... outcome=ERROR declared>=4 executed=4 passed=1 failed=3` (Examples 1–3 crashed with `SIGSEGV` / exit `139`; Example 4 `keep<T: Area>(x: T) -> T` passed).

---

## 3. Root-Cause Analysis & Minimal MIR Fix

### 3.1 Root Cause

1. **Callee ABI (`{ ptr, ptr }` 2-word trait object):**
   - `with_native_bounded_params` (`src/compiler/50.mir/_MirLowering/function_lowering.spl:688`) and `native_bounded_param_types` (`src/compiler/50.mir/_MirLowering/native_trait_registration.spl:230`) rewrite any free-function type parameter `T: Trait` that appears solely as a direct parameter type to `Trait`'s native trait-object ABI (`MirTypeKind.Tuple([Ptr(U8), Ptr(U8)])` = `(data, vtable)`), identical to an explicit trait-object parameter `fn m(x: Area) -> f64`.
   - Direct calls resolve parameter types via `resolved_call_hir_param_types` (`expr_call_return_v1.spl:986`, which applies `native_bounded_param_types`) and wrap concrete arguments into `(data, vtable)` pairs via `coerce_native_trait_object` (`calls_direct_invoke_v1.spl:1530`).
   - By contrast, `fn keep<T: Area>(x: T) -> T` mentions `T` in its return type, so `native_bounded_param_types` excludes `T` and keeps the 1-word erased ABI (`i64 -> i64`), which matches a 1-word struct pointer `Sq` (`ptr -> ptr`).
2. **Function-Value Lowering Gap:**
   - When `k` or `m` is converted to a concrete function value (`fn(Sq) -> f64`), `adapt_erased_typeparam_callable_arg_v1` and `adapt_any_param_callable_arg_v1` (`src/compiler/50.mir/_MirLoweringExpr/calls_lambda_lift_v1.spl:1292,1424`) only generated adapter thunks for `Any` parameters, `TypeParam` scalar parameters, and omitted trailing default parameters.
   - Because `actual_params[0]` was `Named(Area)` and `expected_params[0]` was `Named(Sq)`, `needs_adapt` remained `false`, and the raw symbol `@k` / `@m` (`( { ptr, ptr } ) -> double`) was stored directly into the `fn(Sq) -> f64` (`( ptr ) -> double`) slot.
   - Calling `f(Sq(w: 3.5))` passed the 1-word `Sq` pointer in the first argument register and left the second register (the vtable pointer) uninitialized/zero, crashing with `SIGSEGV at address (nil)` on the first vtable load inside `k`/`m`.

### 3.2 Minimal Repair (`4` MIR Files + `2` Unit Specs)

1. `src/compiler/50.mir/_MirLoweringExpr/calls_lambda_lift_v1.spl`:
   - Added `callable_slot_needs_native_trait_adapt_v1(source_type, target_type)` to detect when a concrete parameter or return crosses a native trait boundary (`Trait`, `Trait?`, or `[Trait]`, where `not native_trait_type_already_matches_v1(source_type, target_type)` and `source_type` is neither `Any` nor an erased `TypeParam`).
   - Updated `adapt_any_param_callable_arg_v1` and `adapt_erased_typeparam_callable_arg_v1` (plus `resolve_callable_arg_actual_hir_type_v1`'s `native_bounded_param_types` normalization) to synthesize the standard non-capturing lifted adapter thunk `__lambda_lift_<n>_<mod>` with the slot's concrete signature whose direct call `Call(arg_value, adapter_args, [])` runs `coerce_native_trait_object` on each trait-bounded/trait-typed argument (and pads any defaulted trailing arguments).
   - Added `result = lw.coerce_native_trait_object(result, body, typed_return)` on the lifted lambda tail return path (`calls_lambda_lift_v1.spl:870`), matching `function_lowering.spl:1767` and `expr_index_return_match_v1.spl:387`, so concrete-to-trait return adaptation (`fn(text) -> Trait = make_concrete`) boxes the returned concrete value into the expected trait object as well.
2. `src/compiler/50.mir/_MirLoweringExpr/expr_field_provenance_v1.spl`:
   - Normalized `SymbolKind.Function` parameter types through `self.native_bounded_param_types(params, ret)` in `try_lower_function_value` so `Var(k)` in an already-trait `fn(Area) -> f64` slot lowers with its real `{ ptr, ptr }` trait-object parameter ABI rather than rejecting `T: Area` as an unresolved `TypeParam`.
3. `src/compiler/50.mir/_MirLoweringStmts/typed_slots_v1.spl`:
   - Routed `lower_outside_body_v1` (module-level `val`/`var` & parameter defaults), `Optional(Function(...))` slots, and conditional `if`/`match` arms in resolved `HirTypeKind.Function` slots through `adapt_erased_typeparam_callable_local_v1` / `thread_cond_slot`.
4. `src/compiler/50.mir/_MirLoweringExpr/method_calls_collection_literals_v1.spl`:
   - Routed `HirTypeKind.Function` array-literal element slots (`[fn(Concrete) -> Ret]`) through `adapt_erased_typeparam_callable_local_v1`.

---

## 4. Verification Matrix (RED -> GREEN & Regressions)

All `8` spec files (`41 / 41` examples) passed on live native LLVM / MIR verification:

| Spec File | Role | Examples (`Passed / Total`) | Exit | Verdict |
|---|---|---:|---:|---|
| `test/01_unit/compiler/mir/native_bounded_generic_function_value_repro_spec.spl` | Bug reproducer (same-mod & imported `k<T: Area>`, `m(x: Area)`, `keep<T: Area>(x: T) -> T`) | `4 / 4` *(was `1/4` RED)* | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/native_bounded_generic_function_value_prevention_spec.spl` | Multi-arg, struct+class impls, default trait methods, all value positions, trailing defaults, `Area?`/`[Area]`, trait returns | `4 / 4` | `0` | **`PASS`** |
| `test/01_unit/compiler/50.mir/imported_function_value_spec.spl` | Imported float/text/i64 function values + direct calls | `3 / 3` | `0` | **`PASS`** |
| `test/01_unit/compiler/50.mir/imported_function_value_prevention_spec.spl` | Imported float function values with defaults & multi-arg `f32` | `2 / 2` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/generic_trait_bound_receiver_spec.spl` | `with_native_bounded_params` & `native_bounded_param_types` ABI invariants | `12 / 12` | `0` | **`PASS`** |
| `test/01_unit/compiler/mir/function_value_refusal_fatal_spec.spl` | `try_lower_function_value` fatal diagnostics & concrete ABI retention | `3 / 3` | `0` | **`PASS`** |
| `test/01_unit/compiler/50.mir/typed_fn_value_untyped_param_spec.spl` | `adapt_any_param_callable_arg_v1` untyped param & `any` return invariants | `12 / 12` | `0` | **`PASS`** |
| `test/01_unit/compiler/50.mir/typed_fn_slot_defaulted_param_repro_spec.spl` | Trailing default parameter callable adapter native execution | `1 / 1` | `0` | **`PASS`** |
| **Total (`8` spec files)** | | **`41 / 41`** | **`0`** | **`PASS`** |

---

## 5. Read-Only Carbon Pack Version & Runtime Guard Checks

### 5.1 Direct Env / Process Runtime Guard
- `sh scripts/audit/direct-env-runtime-guard.shs --working`: **`STATUS: PASS direct-env-runtime-guard`** (exit `0`)
- `sh scripts/audit/direct-env-runtime-guard.shs --staged`: **`STATUS: PASS direct-env-runtime-guard`** (exit `0`)

### 5.2 Carbon Library Pack Check (`config/build/carbon_lib_packs.sdn` Untouched)

1. **Exact output of `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0` (exit `1`):**
   ```text
   FAIL — VERSION_ROLLBACK against origin/release/1.0.0: compiler_hir: semver 3.138.0 -> 3.137.0
   compiler_hir: ABI 3.138 -> 3.137
   compiler_mir: semver 2.279.0 -> 2.277.0
   compiler_mir: ABI 2.279 -> 2.277
   ```
   *(Because `origin/release/1.0.0` advanced past branch base `b659cc4181b8a1522cb51cd67fef1a652a454379` while parallel Wave-6/7 PRs landed.)*

2. **Exact output of `sh scripts/build/build-carbon-libs.shs --check-versions --base b659cc4181b8a1522cb51cd67fef1a652a454379` (isolating this branch's diff against its base, exit `1`):**
   ```text
   schema: simple-carbon-lib-pack-plan-v1
   up_to_date: 12
   rebuild_lib: 0
   relink_only: 0
   rebuild_and_relink: 3
   version_bump_required: 1
   plan |wave, pack, domain, kind, semver, files, action, reason|
       ...
       6, compiler_mir, compiler, library, 2.277.0, 377, VERSION_BUMP_REQUIRED, iface-changed-without-version-bump
       7, compiler_codegen, compiler, library, 2.139.1, 837, REBUILD_AND_RELINK, dep-version-bump-blocked
       7, compiler_interp, compiler, library, 1.14.0, 24, REBUILD_AND_RELINK, dep-version-bump-blocked
       8, compiler_driver, compiler, library, 1.154.0, 1003, REBUILD_AND_RELINK, dep-version-bump-blocked
   FAIL — public interface changed without semver/abi_major bump in config/build/carbon_lib_packs.sdn: compiler_mir
   ```
   - **`compiler_mir` Bump Required?** **YES.** Adding `me callable_slot_needs_native_trait_adapt_v1(source_type: HirType, target_type: HirType) -> bool` on `impl MirLowering` updates `compiler_mir`'s exported method surface (`version_bump_required: 1`, `compiler_mir` needs a minor `semver` + `abi_minor` bump when integrated onto `origin/release/1.0.0`; `config/build/carbon_lib_packs.sdn` was left untouched per lane constraints).

---

## 6. Performance, Memory & Temporary Storage Metrics (`/usr/bin/time -v`)

### 6.1 Command Timing & Peak RSS

| Step / Command | Engine / Binary | Exit | Wall Clock (`m:ss`) | User (`s`) | Sys (`s`) | Peak RSS (`kB`) | Notes |
|---|---|---:|---:|---:|---:|---:|---|
| `S2 native-build same_mod_bounded` *(RED repro)* | `S2` (`642091746b1e...`) | `0` *(run `139`)* | `1:19.38` | `35.82` | `11.33` | `1,685,036` | Populated initial `build/scv`; binary SIGSEGV (`139`) |
| `S2 native-build imported_bounded` *(RED repro)* | `S2` (`642091746b1e...`) | `0` *(run `139`)* | `0:23.12` | `9.25` | `4.81` | `507,540` | Binary SIGSEGV (`139`) |
| `S2 native-build same_mod_trait_param` *(RED repro)* | `S2` (`642091746b1e...`) | `0` *(run `139`)* | `0:06.30` | `3.71` | `1.32` | `356,520` | Binary SIGSEGV (`139`) |
| `S2 native-build same_mod_id_bounded` *(baseline)* | `S2` (`642091746b1e...`) | `0` *(run `0`)* | `0:05.82` | `3.03` | `1.23` | `357,076` | Printed `12.25` |
| `native_bounded_generic_function_value_repro_spec.spl` *(RED)* | `SEED` (`60980a2cfab6...`) | `1` | `1:56.17` | `5.68` | `0.39` | `152,524` *(client)* | `1/4` passed, `3/4` failed |
| `native_bounded_generic_function_value_repro_spec.spl` *(GREEN)* | `SEED` (`60980a2cfab6...`) | `0` | `3:14.82` | `102.40` | `5.22` | `1,865,440` | `4/4` PASS (full LLVM AOT compile + run) |
| `native_bounded_generic_function_value_prevention_spec.spl` *(GREEN)* | `SEED` (`60980a2cfab6...`) | `0` | `3:49.48` | `11.91` | `0.60` | `150,964` *(client)* | `4/4` PASS (full LLVM AOT compile + run) |
| `function_value_refusal_fatal_spec.spl` | `SEED` (`60980a2cfab6...`) | `0` | `0:45.38` | `33.76` | `2.12` | `2,001,064` | `3/3` PASS |
| `generic_trait_bound_receiver_spec.spl` | `SEED` (`60980a2cfab6...`) | `0` | `1:26.33` | `75.20` | `2.37` | `1,947,500` | `12/12` PASS |
| `typed_fn_value_untyped_param_spec.spl` | `SEED` (`60980a2cfab6...`) | `0` | `1:54.80` | `98.21` | `3.01` | `2,241,928` | `12/12` PASS |
| `typed_fn_slot_defaulted_param_repro_spec.spl` | `SEED` (`60980a2cfab6...`) | `0` | `0:44.10` | `2.09` | `0.22` | `150,336` *(client)* | `1/1` PASS |
| `imported_function_value_spec.spl` | `SEED` (`60980a2cfab6...`) | `0` | `2:31.51` | `7.62` | `0.35` | `148,172` *(client)* | `3/3` PASS |
| `imported_function_value_prevention_spec.spl` | `SEED` (`60980a2cfab6...`) | `0` | `1:09.76` | `3.50` | `0.24` | `148,720` *(client)* | `2/2` PASS |
| `build-carbon-libs.shs --check-versions --base origin/release/1.0.0` | `host_sh` | `1` | `0:01.51` | `0.05` | `0.07` | `10,528` | `VERSION_ROLLBACK` (`origin/release/1.0.0` advanced) |
| `build-carbon-libs.shs --check-versions --base b659cc4181b8` | `host_sh` | `1` | `4:03.09` | `59.27` | `8.35` | `212,504` | `compiler_mir` `VERSION_BUMP_REQUIRED` (`1` pack) |

### 6.2 Temporary Storage Accounting & Cleanup

| Scratch / Build Path | Peak Bytes Observed | Retained Bytes After Cleanup |
|---|---:|---:|
| `$WT/build` during `S2 native-build` RED reproduction (`build/scv` + 4 binaries + caches) | `259,909,941` B (`~247.87 MiB`) | `0` B |
| `$WT/build` during RED repro spec run | `758,801` B (`~0.72 MiB`) | `0` B |
| `$WT/build` during GREEN repro + prevention spec runs (`8` linked native executables + `.ll`) | `1,488,684` B (`~1.42 MiB`) | `0` B |
| `$WT/build` during 6 regression spec runs (`7` linked native executables + `.ll`) | `668,060` B (`~0.64 MiB`) | `0` B |
| `/tmp/w7_bounded_fnval_*` | `704` B | `0` B |
