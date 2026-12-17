# Bug: JS-engine cross-module `NATIVE_*` constant resolution blocks the runtime.spl core-purity split

- **ID:** core_purity_runtime_split_blocked_native_const_resolution_2026-07-08
- **Severity:** P2 (blocks the last core-purity violation #35 Step 4; also indicates a latent
  correctness fragility in the JS engine's native-dispatch constant graph).
- **Area:** `src/lib/common/js/engine/runtime.spl` (`JsRuntime` + `NATIVE_*` id constants +
  `dispatch_native`), the `interpreter*` clusters across tiers, the module-system's cross-module
  `val` resolution.
- **Status:** wait-verify (2026-12-08 ARM64: `js_runtime_host_property_spec.spl` 1/1 PASS, `js_runtime_native_const_cross_module_spec.spl` 1/1 PASS, `imported_module_val_const_spec.spl` 7/7 PASS via `bin/local/simple --mode=interpreter`; `common/js/engine/runtime.spl` pure; waiting-for native self-hosted binary run of the JS suite; previously RESOLVED 2026-11-10) (Step 4 completed; header corrected 2026-11-25) — found 2026-07-08 attempting #35 Step 4 (move `JsRuntime` out of the pure CORE
  tier). Steps 1-3 (lzma2 + js/mod + js/module_loader) landed cleanly (`952208f1`, gate
  `core_purity_new` 4→1). Step 4 reverted after the regression below, then
  completed 2026-11-10 — see the final two sections.

## What was attempted (and why it failed)

`common/js/engine/runtime.spl` trips the gate via 5 impure imports (nogc `interpreter*`+`parser`) that
`JsRuntime` pulls in. The plan: keep the **pure** `NATIVE_*` id constants + `dispatch_native` in
common, move the impure `JsRuntime` class to `nogc_sync_mut/js/engine/runtime.spl`, and have the moved
class `use std.js.engine.runtime.{dispatch_native, NATIVE_*}` back from common.

**Result: regression.** `test/01_unit/lib/common/js_runtime_host_property_spec.spl` goes
**pass → fail** (verified by restoring the pre-Step-4 files from the parent commit: 1/0 there, 0/1
with the split). `JsRuntime.initialize()` registers ~30 native functions by id
(`_define_global_fn("parseInt", NATIVE_PARSE_INT)` …); after the move those `NATIVE_*` no longer
resolve to their defined values across the module boundary, so the native-id table + the interpreter
object-store arrays desynchronise.

A minimal probe (`use std.js.engine.runtime.{NATIVE_PARSE_INT}` in a standalone file) fails with
`error: semantic: variable NATIVE_PARSE_INT not found` even though the constant IS defined in common —
i.e. cross-module `val` import of these constants does not resolve the way same-file reference does.

## Why the constant system is already fragile (context)

`interpreter_native.spl` (nogc) imports **~150** `NATIVE_*` from `std.js.engine.runtime`, but common
only **defines ~48** of them (the WEBASSEMBLY/NODE/DATA_VIEW/STREAM/SET_IMMEDIATE families are imported
but undefined). It "works" today only because the toolchain is lenient about importing undefined
`val`s (and a JIT run surfaces `Unknown variable: NATIVE_SET_IMMEDIATE while lowering
JsInterpreter.eval_expression`). So the native-id constant graph is position/order-sensitive and
partially undefined — moving `JsRuntime` (a heavy consumer of it) across the module boundary is not a
mechanical relocation; it perturbs this fragile resolution.

## Options (none is a mechanical purity edit)

1. **Fix the module system**: make cross-module `val`/const import resolve reliably (and reject
   undefined-const imports instead of tolerating them). Largest blast radius but fixes the root.
2. **Full-move**: relocate `NATIVE_*` + `dispatch_native` + `JsRuntime` together to nogc and repoint
   the ~11 constants-only `interpreter*` importers (across all tiers) — risks the same cross-module
   const resolution on the interpreter side; needs the full JS suite to verify.
3. **Reconcile + define the ~100 missing `NATIVE_*`** first (separate correctness fix), then re-attempt
   the split. Untangles the fragility before the move.

Recommend (1) or (3) — both are their own tracked work, not a rider on the purity fix. Until then,
`common/js/engine/runtime.spl` stays the last baselined-adjacent core-purity item (gate
`core_purity_new=1`).

## Resolution note (2026-11-05, work/libbug-w6-corepurity-20261105)

Root cause was NOT a general module-system `val`-resolution defect. Probe
diagnosis (canary: changing the id value in `common/js/engine/runtime.spl` did
not change what a `use std.js.engine.runtime.{NATIVE_JSON_PARSE}` importer
observed) showed that `std.js.engine.runtime` from higher tiers binds
`src/lib/nogc_sync_mut/js/engine/runtime.spl` (tier fallback), while the
"common defines ~48" constants — `NATIVE_PARSE_INT`, `NATIVE_CONSOLE_LOG`,
`NATIVE_MATH_*`, `NATIVE_STRING_*`, `NATIVE_ARRAY_*`, the `*_CONSTRUCTOR`
family, etc. — exist ONLY in `src/lib/common/js/engine/runtime.spl`, reachable
there under the distinct name `std.common.js.engine.runtime`. So cross-module
`use std.js.engine.runtime.{NATIVE_PARSE_INT}` failed with "variable not
found" because the constant genuinely does not exist in the bound copy.

Fix (std-lib only, no purity weakening — the pure constants stay in common as
the single source of truth):

1. `src/lib/common/js/engine/runtime.spl`: the 30 previously private
   `val NATIVE_*` are now `pub val` and are listed in explicit `export`
   statements (mirroring the nogc copy's existing convention).
2. `src/lib/nogc_sync_mut/js/engine/runtime.spl`: `export use
   std.common.js.engine.runtime.{...}` re-exports those 30 constants, so every
   tier whose `std.js.engine.runtime` lookup falls back to this copy resolves
   them. Names the nogc copy already defines locally (a divergent-id duplicate
   set: `NATIVE_FETCH`, `NATIVE_RESPONSE_*`, `NATIVE_STORAGE_*`,
   `NATIVE_BLOB_TEXT`, `NATIVE_NAVIGATOR_GPU_REQUEST_ADAPTER`) keep their local
   values — reconciling those duplicated ids remains separate work (option 3).

Regression spec: `test/01_unit/lib/common/js_runtime_native_const_cross_module_spec.spl`
(RED: `semantic: variable NATIVE_PARSE_INT not found`; GREEN after fix).

## Step 4 completed 2026-11-10 (work/p2fix-librt-20261110, seed-smoke only)

The 2026-11-05 constant-resolution fix unblocked Step 4; this pass completes
the relocation:

- `common/js/engine/runtime.spl` is pure: JsRuntime/PrototypeChain/factory/
  error-ctors removed; 51 NATIVE_* ids + pub/exported dispatch_native remain.
  check-core-lib-purity.shs drops the file (35 -> 34 new violations; the rest
  is other lanes' pre-existing debt and the win_text_access stale entry).
- Consumers of the common JsRuntime repointed to std.js.engine.runtime
  (common/js/mod.spl, gc script_runner, gc browser_session{,_runtime,_storage};
  test js_async_fetch_spec likewise). This also fixes a latent break:
  browser_session called JsRuntime.new_browser, which the common copy never
  implemented.
- fetch-global parity: full runtime now installs `fetch` lazily (fails closed
  without a host window); js_async_fetch_spec green again.
- No ID renumbered: retained cross-module spec pins -10/-1/-20/-30 and stays
  green; host_property spec green. REMAINING (option 3, needs a renumbering
  design + admitted-producer runtime): the 11 duplicate-name divergent IDs and
  the numeric-range collisions inside the full runtime's own table
  (NATIVE_ARRAY_PUSH=-50 vs NATIVE_FETCH=-50; NATIVE_STRING_CHAR_AT=-60 vs
   NATIVE_STORAGE_GET_ITEM=-60) mean a single-ID-owner unification cannot land
  without changing live dispatch values.

Seed-smoke only (Rust seed interpreter); no self-hosted/native claim.

## Header correction 2026-11-25 (work/p2w1-aj-20261125)

The body records the 2026-11-05 constant-resolution fix and the 2026-11-10
Step-4 completion, but the status header still read OPEN; header now matches
the body. Resolution evidence re-verified by source inspection on
`origin/release/1.0.0` (f3bb6b4549b):

- `src/lib/common/js/engine/runtime.spl` is pure: 389 lines, no `JsRuntime`
  class or `PrototypeChain` (header comment at lines 7-24 documents the move
  to `src/lib/nogc_sync_mut/js/engine/runtime.spl` and warns against
  re-adding them); the `NATIVE_*` constants + `dispatch_native` remain as the
  single source of truth.
- The regression spec
  `test/01_unit/lib/common/js_runtime_native_const_cross_module_spec.spl`
  exists in-tree.
- Spec execution not possible on this host: the pinned seed at HEAD rejects
  `@representation_boundary` repo-wide (known source/binary inconsistency),
  so this is inspection-only verification.

Still-open remainder (not this bug): the option-3 ID renumbering — 11
duplicate-name divergent IDs and the in-table numeric collisions
(`NATIVE_ARRAY_PUSH=-50` vs `NATIVE_FETCH=-50`, etc.) — remains separate
tracked work needing a renumbering design, as recorded in the 2026-11-10
section.

## 2026-12-17 Verification Addendum (carbon-bugclose-20261217, thor linux_aarch64)

- Verified on `SEED` (`bin/local/simple`, sha256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`):
  - `test/01_unit/lib/common/js_runtime_host_property_spec.spl`: `1 total, 1 passed, 0 failed`
  - `test/01_unit/lib/common/js_runtime_native_const_cross_module_spec.spl`: `1 total, 1 passed, 0 failed`
  - `test/01_unit/compiler/50.mir/imported_module_val_const_spec.spl`: `7 total, 7 passed, 0 failed`
- Verified `src/lib/common/js/engine/runtime.spl` remains absent from `scripts/check/core_purity_baseline.txt` (`check-core-lib-purity.shs` exited 2 on `thor` due to missing `rg`).
- Verified `STAGE2-8056804` (`run` lane) on `/tmp/carb-L2/probe_js_const.spl` importing `NATIVE_PARSE_INT`, `NATIVE_CONSOLE_LOG`, `NATIVE_MATH_FLOOR`, `NATIVE_JSON_PARSE` from `std.js.engine.runtime`: prints `STAGE2_JS_NATIVE_CONST_OK:-10,-1,-20,-30`, exit 0.
- Native-lane JS suite gate **FAILED** on `STAGE2-8056804`:
  - `STAGE2 native-build --entry src/app/js/main.spl --source src/lib --backend=llvm --runtime-bundle core-c-bootstrap` exited 1 (`lib.common.js.engine.runtime` failed AOT codegen with ICE `unproven-call-origin` for `f64_to_i64`, `js_to_string`, `to_number`, `_digit_val` which live in `interpreter_types.spl` without being imported into `runtime.spl`; `app.js.main` failed HIR on `rt_file_exists` / `rt_cli_get_args`).
  - `STAGE2 test` exited 2 (`CORE-E-OPTIONAL-TOOL`: `simple_test_runner` not installed in slim-core STAGE2 binary).
- Verdict: kept `status=verification_pending` until `lib.common.js.engine.runtime` / JS suite builds and passes on a native self-hosted binary.
