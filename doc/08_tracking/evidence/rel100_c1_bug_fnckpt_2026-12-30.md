# Lane C1 Verification & Transient-Scope Hardening — `native_build_sigsegv_function_checkpoint_with_call_values_2026-12-30` (`2026-12-30`, `linux_aarch64`)

- **Bug ID:** `native_build_sigsegv_function_checkpoint_with_call_values_2026-12-30` (P1)
- **Branch / Base:** `work/rel100-c1-bug-fnckpt-20261230` from `release/1.0.0` (`ac03038f3bd357a167743a55d68092cbde6c1bb0`)
- **Host / Environment:** `linux_aarch64` (`spark-f0ce`)
- **Stage-1 Seed Binary (`rust_seed --mode=interpreter`):** `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple` (`sha256: 60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`)
- **Stage-2 LLVM Binary (`stage2`, built from `90806e7249a5` including PR `#22462` `8ac64f75ae15`):** `/home/yoon/.cache/vp-close-20261230/stage23-post22418/stage2/bin/simple` (`sha256: cb46045323563d3e70998e62279b42f62572ce9f844e3bd8fe45ae3c9cb8aafe`)

---

## 1. Root-Cause Diagnosis of Wave-2 `11/17` Seed Failure (`unit_function_value_use_spec.spl`)

In `doc/08_tracking/evidence/wave2_stage23_post22418_2026-12-30.md`, `test/01_unit/compiler/50.mir/unit_function_value_use_spec.spl` reported `17 / 6 / 11` (`11` positive examples returning `[]` instead of `[...: W-UNIT-VALUE-USED: ...]`) at `SOURCE_SHA = 90806e7249a567f323b3fb809fcfbc040feb6f65`:

1. **Exact Root Cause (historical commit skew at `90806e7249a5`, NOT a seed `.pop()` write-back defect):**
   - At `90806e7249a5`, PR `#22377` (`459ed64ff74f5`) was already merged, changing HIR return-type inference so an unannotated function whose last expression is a call (`fn mk(): typed()` and `fn pick(): typed()`) infers the callee's return type (`i64`) instead of `Unit`.
   - At `90806e7249a5`, `unit_function_value_use_spec.spl` still defined `fn mk(): typed()` and `fn pick(): typed()`. Because both functions returned `i64` rather than `Unit`, `W-UNIT-VALUE-USED` was genuinely empty (`[]`) on all 11 positive examples (`9` in `the value of a function that returns nothing` + `2` added in `#22462` `8ac64f75ae15`), while all 6 negative examples passed (`17 / 6 / 11`).
   - Commit `39ade318ff5d9` (`test(mir): use a function that still returns nothing in the unit value spec`, merged in PR `#22468` `e16ed3bf7d77c` *after* `90806e7249a5`) updated `mk` and `pick` to end in an `if` without `else` (`if typed() > 0: typed()` / `if self.a > 0: typed()`) and added an 18th example preserving `fn made(): typed()` as a non-reported call-tail case.
2. **Seed Interpreter `.pop()` Verification:**
   - Audited `src/compiler_rust/compiler/src/interpreter_helpers/patterns.rs:2830-2893`: identifier-receiver `val _ = _mir_value_call_keys_v1.pop()` calls `release_global_aliases(obj_name, env)`, mutates `Arc::make_mut` via `apply_array_mutation_on_data("pop", ...)`, and returns `Some((obj_name.clone(), new_array_val))` for `sync_flat_global` write-through. On `release/1.0.0` (`ac03038f3bd35`), all 18 existing examples + 2 new checkpoint/teardown examples (**20/20**) pass on `rust_seed --mode=interpreter`.

---

## 2. Residual Transient-Scope Audit & Hardening (`expr_call_return_v1.spl`, `module_lowering.spl`)

Auditing `src/compiler/50.mir/_MirLoweringExpr/expr_call_return_v1.spl` and `src/compiler/50.mir/_MirLowering/module_lowering.spl` against `src/runtime/runtime_native.c` (`rt_core_register_array`, `rt_core_reclaim_transient_immortal`, and `transient_owner_sffi.spl`) identified two remaining transient-scope boundary hazards around module globals `_mir_value_call_keys_v1` and `_mir_value_call_places_v1`:

1. **Per-function teardown leak across checkpoint/scope end:** `release_per_function_working_data_v1()` (`module_lowering.spl:5026`, invoked after every lowered function and at the entry of `checkpoint_fn_transient_scope_v1`) reset all per-function stacks on `MirLowering`, except `_mir_value_call_keys_v1`, `_mir_value_call_places_v1`, `_mir_last_call_result_local_v1`, and `_mir_last_call_symbol_id_v1`. Any early exit from expression/function lowering leaving `len > 0` would retain transient `RtCoreString*` pointers (`"{start}:{end}"` and `"`{sym.name}`"`) inside unwalked module globals across `transient_array_scope_end_v1()`, where `rt_core_reclaim_transient_immortal` frees them.
2. **Lazy module-global initialization inside an active transient scope:** Unlike `_mir_lambda_lift_counters_by_module` (`mir_lambda_lift_counters_promote_v1`) and `_mir_no_mangle_leaf_owners` (`mir_no_mangle_leaf_owners_promote_v1`), nothing promoted `_mir_value_call_keys_v1` or `_mir_value_call_places_v1` before `transient_array_scope_end_v1()` or replaced unpromoted handles on `mir_abort_reverse_reference_scope_v1`. If lazy module initialization ever ran first while Transient Scope #1 was active, `transient_array_scope_end_v1()` would free both `RtCoreArray*` headers while the globals still referenced them.

### Fixes Applied
- `src/compiler/50.mir/_MirLoweringExpr/expr_call_return_v1.spl`:
  - Added `MirLowering.unit_value_reset_v1()` to drain `_mir_value_call_keys_v1` and `_mir_value_call_places_v1` to `len == 0` in place via `.pop()` (zero transient allocation) and reset `_mir_last_call_result_local_v1` / `_mir_last_call_symbol_id_v1`.
  - Added `MirLowering.unit_value_promote_v1() -> bool` using `promote_and_release_transient_owner_root(_mir_value_call_keys_v1)` and `promote_and_release_transient_owner_root(_mir_value_call_places_v1)` (promoting the exact original `SplArray*` handles without array-literal snapshotting, gated by `_mir_value_call_lists_promoted_v1` so subsequent checkpoints/modules pay only a single boolean check).
  - Added `mir_value_call_lists_discard_unpromoted_v1() -> ()` for aborted transient scopes after `transient_array_scope_end_v1()`.
- `src/compiler/50.mir/_MirLowering/module_lowering.spl`:
  - Called `self.unit_value_reset_v1()` in `release_per_function_working_data_v1()`.
  - Called `self.unit_value_promote_v1()` in both `lower_module_transient_scoped` and `checkpoint_fn_transient_scope_v1`.
  - Called `mir_value_call_lists_discard_unpromoted_v1()` in `mir_abort_reverse_reference_scope_v1`.
- `test/01_unit/compiler/50.mir/unit_function_value_use_spec.spl`:
  - Completed Open Item #2 of the bug doc: added a 23-function single-module `lower_module_transient_scoped` test (`crosses the intra-module 16-function checkpoint with calls as values on both sides`) asserting `mir_fn_scope_checkpoint_count_v1() > 1` and verifying accurate `W-UNIT-VALUE-USED` diagnostics both before (`step_2`, line 20) and after (`step_18`, line 68) the intra-module 16-function checkpoint while 18 call-value functions across both sides produce zero false positives.
  - Added `drains any unclosed per-function call-value entries at function teardown` testing `release_per_function_working_data_v1()` cleanup.
- `test/01_unit/compiler/50.mir/mir_fn_scope_checkpoint_spec.spl`:
  - Extended `shortens the call value lists in place` to lock in `promote_and_release_transient_owner_root` and `unit_value_reset_v1` / `unit_value_promote_v1` wiring.

---

## 3. Stage-2 41-Function Call-as-Value `native-build` Reproducer (`>= 4` Cold Runs)

Tested the bug doc's 42-function (`half` + `f1..f40` with `half(half(n)) + half(n)` + `main` calling all 40 with `s = fN(s) + 10`) call-as-value program using Stage-2 LLVM binary `/home/yoon/.cache/vp-close-20261230/stage23-post22418/stage2/bin/simple` (`sha256: cb46045323563d3e70998e62279b42f62572ce9f844e3bd8fe45ae3c9cb8aafe`) with:

```bash
/usr/bin/time -v <stage2>/simple native-build --source <dir> --source src/lib --entry-closure --entry <dir>/main.spl --opt-level=aggressive -o <out>
```

Each of Runs 1–4 used a distinct isolated `XDG_CACHE_HOME` and `SIMPLE_CACHE_DIR` so every run executed full cold frontend parse, HIR lowering, checkpointed MIR lowering (`fn_values_count = 42 > 16`, crossing 2 intra-module transient checkpoints), aggressive LLVM codegen, link, and native binary execution (`Cache: reused 0 modules; rebuilt 1.`, `[hir-cache] hits=0 misses=1`, `[frontend-cache] hits=0 misses=1`):

| Run | SCV State | Build Exit | Cache / Lowering Receipt | Wall Time | User / Sys CPU | Peak RSS (`KiB`) | Built Binary Run |
|---|---|---|---|---|---|---|---|
| Probe 0 | Cold SCV scan (`68,354` lines) | `0` | `hits=0 misses=1`, `reused 0; rebuilt 1` | `1:18.25` (`78.25s`) | `52.31s` / `16.75s` | `1,737,384` (`1.66 GiB`) | `rc=0`, `stdout="sum=40"`, `stderr=""` |
| Run 1 | Cold XDG/HIR/MIR/obj cache | `0` | `hits=0 misses=1`, `reused 0; rebuilt 1` | `0:26.96` (`26.96s`) | `10.89s` / `3.79s` | `748,728` (`731.18 MiB`) | `rc=0`, `stdout="sum=40"`, `stderr=""` |
| Run 2 | Cold XDG/HIR/MIR/obj cache | `0` | `hits=0 misses=1`, `reused 0; rebuilt 1` | `0:16.81` (`16.81s`) | `10.10s` / `2.90s` | `748,444` (`730.90 MiB`) | `rc=0`, `stdout="sum=40"`, `stderr=""` |
| Run 3 | Cold XDG/HIR/MIR/obj cache | `0` | `hits=0 misses=1`, `reused 0; rebuilt 1` | `0:13.72` (`13.72s`) | `9.03s` / `2.51s` | `749,892` (`732.32 MiB`) | `rc=0`, `stdout="sum=40"`, `stderr=""` |
| Run 4 | Cold XDG/HIR/MIR/obj cache | `0` | `hits=0 misses=1`, `reused 0; rebuilt 1` | `0:13.87` (`13.87s`) | `8.50s` / `2.71s` | `715,068` (`698.31 MiB`) | `rc=0`, `stdout="sum=40"`, `stderr=""` |

Additionally, the integration reproducer spec `test/02_integration/compiler/backend/mir_checkpoint_call_values_native_spec.spl` was executed with `SIMPLE_NATIVE_COMPILER=/home/yoon/.cache/vp-close-20261230/stage23-post22418/stage2/bin/simple` (cold `XDG_CACHE_HOME`), building and executing `step_0..step_39` + `half` + `main` and verifying `"rc=0\n144\n"` (**1/1 PASS**, `21,562 ms`, Max RSS `787,452 KiB`).

---

## 4. Unit, Integration & Audit Verification Summary

| Check / Spec | Lane / Runtime | Verdict / Counts | Wall Time | Peak RSS (`KiB`) |
|---|---|---|---|---|
| `test/01_unit/compiler/50.mir/unit_function_value_use_spec.spl` | `rust_seed --mode=interpreter` | **20 / 20 PASS** (`0` failed) | `0:54.25` (`52,235 ms`) | `1,938,292` |
| `test/01_unit/compiler/50.mir/mir_fn_scope_checkpoint_spec.spl` | `rust_seed --mode=interpreter` | **7 / 7 PASS** (`0` failed) | `2:37.72` (`154,571 ms`) | `2,004,804` |
| `test/01_unit/compiler/50.mir/unit_function_value_use_imported_spec.spl` | `rust_seed --mode=interpreter` | **13 / 13 PASS** (`0` failed) | `3:13.74` (`184,086 ms`) | `2,003,884` |
| `test/02_integration/compiler/backend/mir_checkpoint_call_values_native_spec.spl` | `rust_seed --mode=interpreter` driving `stage2` (`SIMPLE_NATIVE_COMPILER`) | **1 / 1 PASS** (`0` failed) | `0:24.05` (`21,562 ms`) | `787,452` |
| `scripts/audit/direct-env-runtime-guard.shs --working` & `--staged` | Shell audit | **PASS** | `< 1s` | N/A |
| `scripts/check/check-any-warn-rules-ratchet.shs --selftest` | Shell gate | **PASS** (`6/6` fixtures) | `< 1s` | N/A |

---

## 5. Bug Shard Status Eligibility (`verification_pending` vs `closed`)

`doc/08_tracking/bug/db/native_build_sigsegv_function_checkpoint_with_call_values_2026-12-30.sdn` was intentionally left untouched in this branch to avoid `.csm` seal contention.

- **Distinct Reproducer + Prevention Specs (`check-bug-close-evidence.shs`):** **SATISFIED.** Three distinct specs exist and pass:
  - Reproducer (compiled native Stage-2): `test/02_integration/compiler/backend/mir_checkpoint_call_values_native_spec.spl` (`1/1 PASS`)
  - Prevention 1 (intra-module >16-fn checkpoint + `W-UNIT-VALUE-USED` + teardown reset): `test/01_unit/compiler/50.mir/unit_function_value_use_spec.spl` (`20/20 PASS`)
  - Prevention 2 (41-fn checkpointed MIR lowering + in-place `.pop()` & root-promotion structural guard): `test/01_unit/compiler/50.mir/mir_fn_scope_checkpoint_spec.spl` (`7/7 PASS`)
- **Recommended Shard Disposition:** **`verification_pending`** (keep primary status `open` + v2 `bug_blockers` row `blk_simpleos_rc_smoke_and_pin` until the first published RC containing `#22462` runs the `ormastes/simple-os` native smoke and bumps the `rc.87` pins in `ormastes/simple-os/.github/workflows/{ci,release}.yml`, as explicitly required by Open Item #1 of `doc/08_tracking/bug/native_build_sigsegv_function_checkpoint_with_call_values_2026-12-30.md`). All `simple`-repository acceptance criteria (41-function `native-build` reproducer 4/4+ PASS on Stage-2 `cb460453`, Open Item #2 >16-function single-module spec, and transient-scope reset/promotion hardening) are complete.

---

## 6. Perf / Memory / Storage Impact

- **Perf (CPU / Latency):**
  - `unit_value_reset_v1()` runs once per lowered function when `_mir_value_call_keys_v1` is already empty (`len == 0`), adding 2 integer `len() > 0` checks (`O(1)`, zero allocations).
  - `unit_value_promote_v1()` promotes the 2 empty list headers once on the first paused scope (`_mir_value_call_lists_promoted_v1 = true`) and short-circuits via a single boolean check on all subsequent checkpoints/modules.
  - Measured `unit_function_value_use_spec.spl` duration: `52,235 ms` for **20** examples (vs `58,968 ms` baseline for 18 examples).
  - Measured Stage-2 `native-build --opt-level=aggressive` on the 42-function call-as-value reproducer: `13.72s`–`16.81s` warm-SCV / cold-compile (`26.96s` first run).
- **Memory (RSS / Allocations):**
  - Zero allocations added inside transient scopes; eliminates unpromoted list-header and early-return transient `RtCoreString*` retention across checkpoints.
  - Peak RSS: `715,068`–`749,892 KiB` (`698`–`732 MiB`) across Runs 1–4 of Stage-2 `native-build` (`787,452 KiB` for `mir_checkpoint_call_values_native_spec.spl`; `1,938,292`–`2,004,804 KiB` for full-compiler seed interpreter unit specs).
- **Storage (Disk / Cache Footprint):**
  - Zero cache format changes; all temporary reproducer directories (`build/`, `/tmp/rel100-c1-fnckpt-*`) removed via `shutil.rmtree` (`0` untracked or `/tmp` leftovers).
