# Carbon Release 1.0.0 — Lane W1-D (`w1-js-wasm`) Evidence Report (2026-12-19)

## 1. Environment & Tooling Provenance

- **Lane**: `W1-D` (`w1-js-wasm` — JS Runtime Libraries, Map/Set Iterators, BigInt, and WASM Memory/i64 JS-API)
- **Worktree**: `/home/yoon/dev/wt-rel100-carbon/w1-js-wasm` (base commit `b9d4e0ff052`)
- **Host / Environment ID**: `linux_aarch64_gb10` (Linux aarch64)
- **Scratch Directory**: `TMPDIR=/home/yoon/dev/wt-rel100-carbon/tmp` (`/dev/shm` unused)
- **Binaries & Exact SHA-256 Digests**:
  - `SEED_SIMPLE`: `/home/yoon/dev/simple/bin/local/simple`
    - `artifact_digest`: `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
    - `stage`: `seed`, `execution_mode`: `interpreter`, `backend`: `rust_seed`

---

## 2. Target Summary & Outcomes (6 TODOs)

| TODO ID | Area | New Status | Disposition | Summary |
|---|---|---|---|---|
| `706` | `js_engine` | `closed` | `completed` | Fixed lodash/immer/rxjs runtime & parser gaps; graduated `utility_libs_in_development_spec.spl` (**3/3 PASS**), `utility_libs_sanity_spec.spl` (**3/3 PASS**), `js_lib_gaps_spec.spl` (**20/20 PASS**). |
| `707` | `js_engine` | `closed` | `completed` | Fixed moment locale `_abbr` / `moment.utc` execution gaps; graduated `date_libs_in_development_spec.spl` (**1/1 PASS**), `date_libs_sanity_spec.spl` (**4/4 PASS**), `js_lib_gaps_spec.spl` (**20/20 PASS**). |
| `708` | `js_engine` | `closed` | `completed` | Fixed Handlebars (`Symbol` constructor/prototype + `Function`/`toString`), marked (lookaround/backrefs/ES2022 private class members/`.at()`), and highlight.js (`const` closure capture, catch shadowing, NFE, class static inheritance); graduated `template_libs_in_development_spec.spl` (**3/3 PASS**), `template_libs_sanity_spec.spl` (**3/3 PASS**), `js_lib_gaps_spec.spl` (**20/20 PASS**). |
| `712` | `js_engine` | `closed` | `completed` | Replaced array returns in `Map.prototype.{keys,values,entries}` and `Set.prototype.{keys,values,entries}` with live ES2015 `Symbol.iterator` objects (`Map Iterator` / `Set Iterator`, live mutation in `for-of`, `IteratorClose`); deterministic UTC-only page clock (`JS_CLOCK_EPOCH_MS + virtual_timer`) matches Chrome `TZ=UTC` oracle; `js_builtins_sanity_spec.spl` (**45/45 PASS**), `js_builtins_in_development_spec.spl` (**1/1 PASS**), `js_map_set_iterator_bigint_spec.spl` (**6/6 PASS**). |
| `717` | `wasm` | `closed` | `completed` | Exported `WebAssembly.Memory.buffer` `ArrayBuffer` is now backed directly by engine linear memory via `WasmEngineStore` (`bind_instance_buffer`, `has_backed_buffer`, `read_buffer_byte`, `write_buffer_byte`), removing property-keyed byte mirroring onto `buffer_id`; `wasm_js_api_spec.spl` (**13/13 PASS**), `wasm_engine_core_spec.spl` (**16/16 PASS**), `wasm_instance_store_gc_spec.spl` (**4/4 PASS**). |
| `718` | `wasm` | `closed` | `completed` | Added `JsValue.BigInt(v: text)` across JS type headers, pure-Simple arbitrary-precision `js_bigint.spl`, BigInt literals/operators/`BigInt.asIntN`/`asUintN`, and lossless WASM `i64 <-> BigInt` bridging across exports, host imports, and `WebAssembly.Global`; moved `bigint` test out of `wasm_js_api_pending_spec.spl` into `wasm_js_api_spec.spl` (**13/13 PASS**), `js_map_set_iterator_bigint_spec.spl` (**6/6 PASS**), `js_numeric_literal_spec.spl` (**8/8 PASS**). |

---

## 3. Code & Test Changes in Worktree (28 files)

### Modified Source Files (19)
- `src/lib/common/js/types/js_types.spl` — Added `BigInt(v: text)` variant to `JsValue`.
- `src/lib/js/types/js_types.spl` — Re-exported `BigInt` helpers/types alongside `JsValue`.
- `src/lib/nogc_sync_mut/js/types/js_types.spl` — Added `BigInt(v: text)` variant to `JsValue`.
- `src/lib/nogc_sync_mut/js/conformance/runner.spl` — Updated conformance runner value display for `JsValue.BigInt`.
- `src/lib/nogc_sync_mut/js/engine/interpreter_array_methods.spl` — Added `Array.prototype.at`, custom `toString` support in `Array.join`, and spread/alias constructor alignment.
- `src/lib/nogc_sync_mut/js/engine/interpreter_async.spl` — Microtask / coroutine drain fixes.
- `src/lib/nogc_sync_mut/js/engine/interpreter_eval.spl` — Fixed `const` closure capture, catch parameter shadowing, `BigInt` literals/operators, NFE binding, `Proxy`/`Reflect`, `for-of` `IteratorClose`, `try/return` throw propagation, and ES2022 private class members.
- `src/lib/nogc_sync_mut/js/engine/interpreter_eval_member.spl` — Computed member prototype dispatch (`a[k](...)`), `in`/`Reflect.has` on `Array`, and `Proxy` member traps.
- `src/lib/nogc_sync_mut/js/engine/interpreter_exec.spl` — Fixed `exec_return` throw check, lazy `exec_for_of_iterator_with` for `Symbol.iterator` objects, and class `prototype.constructor` + static `__proto__` inheritance.
- `src/lib/nogc_sync_mut/js/engine/interpreter_native.spl` — Wired `Symbol`, `BigInt`, `Proxy`/`Reflect`, `Function()`, `RegExp` unicode/hex escapes + lookarounds/backrefs + `lastIndex`, `WasmEngineStore.bind_instance_buffer` direct linear-memory `ArrayBuffer` backing (`#717`), and lossless WASM `i64 <-> BigInt` host/global/export bridging (`#718`).
- `src/lib/nogc_sync_mut/js/engine/interpreter_object.spl` — Added `wasm_engine` backed-buffer byte read/write and `byteLength` routing (`#717`), `_setup_bigint_global` (`#718`), and live `Symbol.iterator` `Map Iterator` / `Set Iterator` objects in `JS_BUILTIN_POLYFILL_SOURCE` (`#712`, retiring the old array-return TODO comment).
- `src/lib/nogc_sync_mut/js/engine/interpreter_string_methods.spl` — Fixed `String.prototype.split(regexp)` with capture groups and regex handling.
- `src/lib/nogc_sync_mut/js/engine/interpreter_types.spl` — Added `JsValue.BigInt` equality, `typeof`, `to_boolean`, and `js_to_string` rules.
- `src/lib/nogc_sync_mut/js/engine/jobs/coroutine.spl` — Coroutine iterator / generator support updates.
- `src/lib/nogc_sync_mut/js/engine/parser.spl` — Minified `new(X)`, `delete(x)`, `const[...]`/`let{...}`/`var[...]`, BigInt literals (`123n`, `0xffn`, `0o77n`, `0b1010n`, `1_000n`), and ES2022 private class members.
- `src/lib/nogc_sync_mut/js/engine/runtime.spl` — Exported `NATIVE_BIGINT_*` / `NATIVE_ARRAY_ITERATOR` IDs and store-back fixes on `JsRuntime` registration helpers.
- `src/lib/nogc_sync_mut/js/engine/runtime_ids.spl` — Added `NATIVE_BIGINT_CONSTRUCTOR`, `NATIVE_BIGINT_AS_INT_N`, `NATIVE_BIGINT_AS_UINT_N`, and `NATIVE_ARRAY_ITERATOR`.
- `src/lib/nogc_sync_mut/js/wasm/wasm_engine_store.spl` — Added linear-memory buffer binding (`bind_instance_buffer`, `alloc_standalone_buffer`, `has_backed_buffer`, `buffer_byte_length`, `read_buffer_byte`, `write_buffer_byte`, GC pruning) and `wasm_engine_link_slots` / `wasm_slot_to_js_value` / `wasm_js_bigint_to_slot`.
- `src/lib/nogc_sync_mut/js/wasm/wasm_exec.spl` — Added `WasmInstance.read_byte` and `WasmInstance.write_byte` synchronized with `mem_words`.

### New Source & Spec Files (2)
- `src/lib/nogc_sync_mut/js/types/js_bigint.spl` — Pure-Simple arbitrary-precision decimal BigInt arithmetic and exact 64-bit two's-complement conversion (`js_bigint_from_i64`, `js_bigint_to_i64_wrap`).
- `test/01_unit/lib/nogc_sync_mut/js/engine/js_map_set_iterator_bigint_spec.spl` — 6 unit tests covering `#712` (Map/Set live `Symbol.iterator` objects + deterministic UTC clock) and `#718` (BigInt literals, arithmetic, bitwise ops, `BigInt.asIntN`/`asUintN`, TypeErrors).

### Modified Spec Files (7)
- `test/01_unit/lib/nogc_sync_mut/js/engine/js_lib_gaps_spec.spl` — Expanded to 20 unit specs covering `#706`, `#707`, `#708`, `#709`.
- `test/01_unit/lib/nogc_sync_mut/js/wasm/wasm_js_api_spec.spl` — Added `#717` direct linear-memory `ArrayBuffer` test and `#718` WASM `i64 <-> BigInt` test (13 examples total).
- `test/01_unit/lib/nogc_sync_mut/js/wasm/wasm_js_api_pending_spec.spl` — Removed graduated `bigint` case and `#718` header comment; 6 unrelated pending proposal cases remain under `@tag:in-development` (`trap_throws`, `simd`, `tail`, `custom_sections`, `error_classes`, `validate_invalid`).
- `test/03_system/feature/js/js_builtins_sanity_spec.spl` — Added Map/Set `Symbol.iterator` sanity test (45 examples total).
- `test/03_system/feature/js/libs/date_libs_in_development_spec.spl` — Removed `# @tag:in-development` (graduated for `#707`).
- `test/03_system/feature/js/libs/template_libs_in_development_spec.spl` — Removed `# @tag:in-development` (graduated for `#708`).
- `test/03_system/feature/js/libs/utility_libs_in_development_spec.spl` — Removed `# @tag:in-development` (graduated for `#706`).

---

## 4. Verification Runs (`SEED_SIMPLE` `--mode=interpreter --no-session-daemon`)

All specs below were executed directly in `/home/yoon/dev/wt-rel100-carbon/w1-js-wasm` with `SIMPLE_LIB=/home/yoon/dev/wt-rel100-carbon/w1-js-wasm/src` and `TMPDIR=/home/yoon/dev/wt-rel100-carbon/tmp`:

### Unit Specs
- `test/01_unit/lib/nogc_sync_mut/js/engine/js_lib_gaps_spec.spl`: **20 total, 20 passed, 0 failed** (`4460ms`)
- `test/01_unit/lib/nogc_sync_mut/js/engine/js_map_set_iterator_bigint_spec.spl`: **6 total, 6 passed, 0 failed** (`60675ms`)
- `test/01_unit/lib/nogc_sync_mut/js/wasm/wasm_js_api_spec.spl`: **13 total, 13 passed, 0 failed** (`53682ms`)
- `test/01_unit/lib/nogc_sync_mut/js/wasm/wasm_engine_core_spec.spl`: **16 total, 16 passed, 0 failed** (`4287ms`)
- `test/01_unit/lib/nogc_sync_mut/js/wasm/wasm_instance_store_gc_spec.spl`: **4 total, 4 passed, 0 failed** (`5625ms`)
- `test/01_unit/lib/nogc_sync_mut/js/engine/js_numeric_literal_spec.spl`: **8 total, 8 passed, 0 failed** (`4254ms`)
- `test/01_unit/lib/nogc_sync_mut/js/wasm/wasm_js_api_pending_spec.spl` (`@tag:in-development`, non-target pending WASM proposals): **6 total, 1 passed, 5 failed** (`error_classes` passed; `trap_throws`, `simd`, `tail`, `custom_sections`, `validate_invalid` remain unimplemented outside `#717`/`#718` scope)

### System & Conformance Specs
- `test/03_system/feature/js/js_builtins_sanity_spec.spl`: **45 total, 45 passed, 0 failed** (`146459ms`)
- `test/03_system/feature/js/js_builtins_in_development_spec.spl`: **1 total, 1 passed, 0 failed** (`31544ms`)
- `test/03_system/feature/js/libs/utility_libs_in_development_spec.spl`: **3 total, 3 passed, 0 failed** (`220958ms`)
- `test/03_system/feature/js/libs/date_libs_in_development_spec.spl`: **1 total, 1 passed, 0 failed** (`93039ms`)
- `test/03_system/feature/js/libs/template_libs_in_development_spec.spl`: **3 total, 3 passed, 0 failed** (`642296ms`)
- `test/03_system/feature/js/libs/utility_libs_sanity_spec.spl`: **3 total, 3 passed, 0 failed** (`149424ms`)
- `test/03_system/feature/js/libs/date_libs_sanity_spec.spl`: **4 total, 4 passed, 0 failed** (`79382ms`)
- `test/03_system/feature/js/libs/template_libs_sanity_spec.spl`: **3 total, 3 passed, 0 failed** (`114198ms`)
- `test/03_system/app/browser/feature/wasm_validate_general_spec.spl`: **14 total, 14 passed, 0 failed** (`39241ms`)
- `test/03_system/feature/js/es2015_conformance_spec.spl`: **38 total, 38 passed, 0 failed** (`2381ms`)
- `test/03_system/feature/js/es5_conformance_spec.spl`: **54 total, 54 passed, 0 failed** (`3385ms`)
- Pre-existing unrelated check note: `test/03_system/app/browser/feature/browser_eval_error_side_effects_spec.spl` failed `0/1` (`expected Uncaught: after-write to equal after-write`) due to pre-existing `Uncaught: ` prefix in `runtime.spl:277` / `interpreter_exec.spl:103` (untouched by this lane).

### Static Audits
- `sh scripts/audit/direct-env-runtime-guard.shs --working`: **PASS** (`STATUS: PASS direct-env-runtime-guard`)
- `check-nil-outside-unsafe-added.shs --rank` delta check across all 28 modified/new `.spl` files: **0 added `nil` outside `unsafe`** (`cur <= base` on all 28 files).
- `find doc/06_spec -name '*_spec.spl' | wc -l`: **0**.
- `sh scripts/check/check-open-bug-todos.shs`: **0 linked open bugs** for `#706`, `#707`, `#708`, `#712`, `#717`, `#718`.

---

## 5. Post-Rebase Verification & Exact-Head Review Hardening

- **Rebased Worktree**: `/home/yoon/dev/wt-rel100-carbon/int-w1c` onto `origin/release/1.0.0` (including PR #18530 `cff2987f520` perf improvements and Wave 1B PR #18559).
- **Tier-Explicit Imports**:
  - Added tier-explicit `use std.nogc_sync_mut.js.engine.interpreter_types.{strict_equals}` in `src/lib/gc_async_mut/web/browser_session.spl` and `src/lib/gc_async_mut/web/browser_session_runtime.spl` (fixing a pre-existing missing-import collision exposed by Wave 1B `#934 (c)-root`).
  - Converted 7 newly added `use std.js.types.*` lines in `src/lib/nogc_sync_mut/js/**` to tier-explicit `use std.nogc_sync_mut.js.types.*` (`check-tierless-std-js-imports.shs src/lib` stays at baseline `164`, `0` net delta).
- **Exact-Head Review Hardening (`VERDICT: APPROVE (P0=0, P1=0, P2=0)`)**:
  - `src/lib/nogc_sync_mut/js/types/js_bigint.spl`: added `JS_BIGINT_MAX_BITS = 65536` guards in `js_bigint_pow`, `js_bigint_shl`/`js_bigint_shr`, and fast-path/cap in `js_bigint_as_uint_n`/`js_bigint_as_int_n`, plus `@allow(primitive_api)` on the 7 JS/WASM `f64`/`i64` boundary helpers (`push-primitive-api-added` PASS).
  - `src/lib/nogc_sync_mut/js/wasm/wasm_exec.spl`: added `if wi >= 0 and wi < words.len():` bounds check in `WasmInstance.write_byte`.
  - `src/lib/nogc_sync_mut/js/wasm/wasm_engine_store.spl`: clamped `pages` to `WASM_MAX_PAGES` in `alloc_standalone_buffer`.
- **Re-Verification on Wave 1B Tip Seed**: `/home/yoon/dev/wt-rel100-carbon/cargo-target-w1c/bootstrap/simple` (`artifact_digest`: `3ce60aa4df0576543c0a45106abefb4f9c722bb3d0a0bdefdfa07ebe9eb8ce05`) — **all 17 specs PASS (`0` failed)**:
  - Post-hardening re-runs: `js_lib_gaps_spec.spl` (**20/20**), `js_map_set_iterator_bigint_spec.spl` (**6/6**), `wasm_js_api_spec.spl` (**13/13**), `wasm_engine_core_spec.spl` (**16/16**), `wasm_instance_store_gc_spec.spl` (**4/4**), `js_builtins_sanity_spec.spl` (**45/45**), `js_builtins_in_development_spec.spl` (**1/1**), `utility_libs_in_development_spec.spl` (**3/3**), `date_libs_in_development_spec.spl` (**1/1**), `template_libs_in_development_spec.spl` (**3/3**), `utility_libs_sanity_spec.spl` (**3/3**), `date_libs_sanity_spec.spl` (**4/4**), `template_libs_sanity_spec.spl` (**3/3**).
  - Rebased runs: `js_numeric_literal_spec.spl` (**8/8**), `es2015_conformance_spec.spl` (**38/38**), `es5_conformance_spec.spl` (**54/54**), `wasm_validate_general_spec.spl` (**14/14**).
