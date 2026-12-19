# Difficult TODO Verification Evidence — Lane `core-zip-web` (`#782`, `#715`, `#709`)

Date: 2026-12-19
Environment: `windows_x86_64_msvc`
Worktree: `C:\dev\wt\rel100-diff-core-zip-web-20261219`
Branch: `work/rel100-diff-core-zip-web-20261219`
Base SHA: `66e4972d35ef1b7b9b4e29b8e6b3cbabc41efeb8`
Runtime: `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe` (pure-Simple self-hosted)

## Summary of Code Changes

### TODO `#782` — `(release-extraction) Implement bounded safe extraction for the acquired archive envelope`
- `src/lib/nogc_sync_mut/io/retained_flat_zip.spl`:
  - Fixed `u64` overflow in ZIP64 EOCD locator offset validation (`z64_offset > locator_offset or locator_offset - z64_offset != 56u64`).
  - Rejected orphan classic EOCD `disk_count == 65535` sentinel when no ZIP64 EOCD record is present (`ZIP_RETAINED_ZIP64_UNSUPPORTED`).
  - Added decompression-ratio bomb guard for DEFLATE members (`ZIP_RETAINED_MAX_EXPANSION_RATIO = 1000u64`, `ZIP_RETAINED_RATIO_MIN_EXPANDED_BYTES = 65536u64`) returning `ZIP_RETAINED_EXPANSION_RATIO` before inflation.
  - Replaced self-hosted-incompatible `text.lower()` calls with `std.common.string_core.str_to_lower`.
  - Replaced `crc32(inflated.output)` (which depended on unbound `rt_typed_bytes_u32_le_at` in the Windows interpreter) with portable `crc32_finalize(crc32_update_portable(crc32_init(), inflated.output))`.
  - Rewrote non-literal self-plus assignments (`x = x + expr`) via temporaries to avoid the prebuilt `rc.71` interpreter `merge` desugaring bug on integers.
- `src/lib/nogc_sync_mut/package/safe_extract.spl`:
  - Added overflow-safe `_checked_archive_ceiling` and gzip bomb ratio guard `_effective_gzip_ceiling` (`1000x`, floor `65536` bytes) applied in `extract_targz_bytes_to_private_stage`.
  - Enforced `limits.max_entries` and `limits.max_path_bytes` in `extract_retained_zip_file_to_private_stage`, using `_checked_archive_ceiling` for `max_open_bytes`.
  - Replaced `norm_path.lower()` with `str_to_lower(norm_path)` (fixing runtime failure on `simple.exe`).
  - Rewrote non-literal self-plus assignments (`total_bytes = total_bytes + ...`, `acc = acc + ...`) via temporaries (fixing `unresolved method call: merge (receiver kind i64)` on `simple.exe`).
- `src/lib/nogc_sync_mut/archive/zip.spl`:
  - Guarded `zip_entries` and `zip_extract` against negative `i32`-wrapped `comp_size`, `uncomp_size`, `local_offset`, `name_len`, `extra_len`, `comment_len`, and `data_start` overflow.
  - Rewrote `pos = pos + step` via temporary.
- `test/01_unit/lib/nogc_sync_mut/package/safe_extract_spec.spl`:
  - Removed self-hosted-incompatible `Result.unwrap()`/`.is_ok()`/`.is_err()` calls in favor of explicit `match` helpers.
  - Added Windows `env_get("TEMP")` / `env_get("TMP")` temp-root fallback with `/` normalization.
  - Added regression test enforcing `max_entries` and `max_path_bytes` on `extract_retained_zip_file_to_private_stage`.
- `test/01_unit/lib/nogc_sync_mut/archive/retained_zip64_extract_spec.spl`:
  - Removed self-hosted-incompatible `Result.unwrap()`/`.unwrap_err()`/`.is_ok()` calls in favor of explicit `match` helpers.
  - Switched fixture CRC computation to portable `crc32_update_portable`.
  - Added Windows `env_get("TEMP")` / `env_get("TMP")` temp-root fallback with `/` normalization.
  - Added regression test covering `u64::MAX` ZIP64 locator offset overflow refusal, orphan EOCD disk-count sentinel refusal, and >1000:1 DEFLATE bomb refusal.

### TODO `#715` — Layout readback for scripts in `src/lib/gc_async_mut/web/browser_session.spl`
- Fixed stale `getComputedStyle(el).width` / `.height` after JS-driven DOM/style relayout (e.g., flex/grid child append) by tracking `el.__simple_host_size_fresh` (reset on host publish when `__simple_laid_sig === undefined && __simple_computed`, cleared on `__simple_layout_node`) and reading `__simple_doc_rect` for non-inline elements.
- Fixed default `8px` `BODY` margin in `__simple_eff_style` when host `__simple_computed` is absent.
- Added `:root` selector matching in `__simple_match_compound`.
- Added `window.scrollBy` alongside `window.scrollTo`.
- Replaced `Option`/`Result.unwrap()`/`.is_ok()`/`.is_err()` in `test/01_unit/lib/gc_async_mut/gpu/browser_engine/script/layout_readback_spec.spl` with explicit `match` helpers.

### TODO `#709` — JS UI library runtime gaps (Preact / jQuery / ReactDOM / Vue / Alpine)
- `src/lib/nogc_sync_mut/js/engine/interpreter_eval_member.spl`:
  - Fixed `Object.create(null)` fallback bug in `eval_member` so `Object.prototype` methods (`toString`, `hasOwnProperty`, `isPrototypeOf`, `propertyIsEnumerable`, `valueOf`, `toLocaleString`) are only synthesized when `__proto__` is not `null` (matching `interpreter_eval.spl:361`).
- `src/lib/gc_async_mut/web/browser_session.spl` (minimal DOM surface needed by Preact/jQuery/Alpine):
  - Maintained `previousSibling`, `nextSibling`, `previousElementSibling`, `nextElementSibling` in `__simple_sync_kids`.
  - Added `localName`, `namespaceURI`, `ownerDocument`, synced `attributes` array (`__simple_sync_attrs`), `contains`, `cloneNode`, `getElementsByTagName`, `getElementsByClassName`.
  - Added `document.createElementNS`, `document.createDocumentFragment`, `document.getElementsByTagName`, `document.getElementsByClassName`, `document.getElementsByName`, `document.head` fallback, `document.nodeType = 9`.
  - Added missing minimal `Node`, `Element`, `HTMLElement`, `DocumentFragment`, and `MutationObserver` constructors when undefined (unblocking Alpine top-level `new MutationObserver(...)` and `window.Element.prototype`).
- `test/01_unit/lib/nogc_sync_mut/js/engine/js_lib_gaps_spec.spl`:
  - Added regression test verifying `Object.create(null)` has no `Object.prototype` fallbacks and verifying jQuery `({}).hasOwnProperty.toString.call(Object)` plus `String`/`Number`/`Boolean.prototype.toString.call(...)`.

## Exact Verification Commands, Exit Codes, and Counts

1. `Set-Location C:\dev\wt\rel100-diff-core-zip-web-20261219; C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe test test/01_unit/lib/nogc_sync_mut/package/safe_extract_spec.spl` (baseline)
   - Exit code: `1` (Duration: `16m35s`, included cold SCV scan of 110,145 lines)
   - Result: `0 passed, 1 failed` (`Process exited with code 1`; trailing `test-db` lane also failed with pre-existing `rc.71` bug: `Interpret error in app.test_runner_new.test_db_lane_main: invalid operands for <=`).

2. `Set-Location C:\dev\wt\rel100-diff-core-zip-web-20261219; $env:SIMPLE_LIB = "src"; C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run test/01_unit/lib/nogc_sync_mut/package/safe_extract_spec.spl`
   - Run 1 (baseline): Exit code `1`, `0 passed` — `unresolved method call: unwrap (receiver kind result) at safe_extract_spec.spl:44:22`.
   - Run 2 (after `match` helpers): Exit code `1`, `1 passed` — `unresolved method call: lower (receiver kind text) at safe_extract.spl:170:26`.
   - Run 3 (after `str_to_lower`): Exit code `1`, `1 passed` — `unresolved method call: merge (receiver kind i64) at safe_extract.spl:190:13`.
   - Run 4 (after self-plus rewrite + indentation fix): Exit code `0` (runner prints `ok`/`FAILED` per `it`), **`4 passed, 1 failed`**.
   - Run 5 (diagnostic error text): Exit code `0`, **`4 passed, 1 failed`** — failed `it` message: `Expected , got secure temporary directory creation failed` (Windows `rt_secure_temp_dir` runtime primitive returns empty/failure).
   - Run 6 (final, with `/` normalization in `_temp_root()`): Exit code `0`, **`4 passed, 1 failed`** — exact same `secure temporary directory creation failed` error.
   - Passed examples (4/5): path traversal/absolute/drive/backslash/depth; symlinks/hardlinks/special/duplicates/collisions; entry/single/total byte budgets and declared mismatch; retained ZIP `max_entries` and `max_path_bytes` enforcement.

3. `Set-Location C:\dev\wt\rel100-diff-core-zip-web-20261219; $env:SIMPLE_LIB = "src"; C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run test/01_unit/lib/nogc_sync_mut/archive/retained_zip64_extract_spec.spl`
   - Run 1 (after `match` helpers): Exit code `1` — `invalid operands for bitwise op=15: left=nil right=i64` (from `crc32` calling unbound `rt_typed_bytes_u32_le_at`).
   - Run 2 (after switching to `crc32_update_portable` + `str_to_lower` + overflow/bomb guards): Exit code `1` — `no match arm matched` (pre-existing runtime/interpreter issue during ZIP64 fixture execution on Windows self-hosted interpreter; exact passing count `0 passed` before crash).

4. `Set-Location C:\dev\wt\rel100-diff-core-zip-web-20261219; $env:SIMPLE_LIB = "src"; C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run test/01_unit/lib/gc_async_mut/gpu/browser_engine/script/layout_readback_spec.spl`
   - Exit code: `1` (Duration: `20m31s`, 560-module closure)
   - Result: parsed and lowered cleanly; failed at runtime inside unowned file `src/lib/gc_async_mut/gpu/browser_engine/html_tokenizer.spl:240:62` with `unresolved method call: slice (receiver kind array)` (`0 passed` before crash).

5. `Set-Location C:\dev\wt\rel100-diff-core-zip-web-20261219; $env:SIMPLE_LIB = "src"; C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run test/01_unit/lib/nogc_sync_mut/js/engine/js_lib_gaps_spec.spl`
   - Exit code: `1` (Duration: `5m28s`, 201-module closure)
   - Result: `interpreter_eval_member.spl` parsed and lowered cleanly; failed in first pre-existing describe block (`Symbol and core-js polyfill support (#708)`) with `array index out of bounds` (`0 passed` before crash).

6. `Set-Location C:\dev\wt\rel100-diff-core-zip-web-20261219; & 'C:\Program Files\Git\bin\bash.exe' -lc 'sh scripts/audit/direct-env-runtime-guard.shs --working'`
   - Exit code: `0`
   - Output: `STATUS: PASS direct-env-runtime-guard`

7. `node <scratch>/check_browser_js.js` (syntax + VM smoke verification of embedded JS strings extracted from `src/lib/gc_async_mut/web/browser_session.spl`)
   - Exit code: `0`
   - Output: `JS_SYNTAX_OK { shared: 16827, boot: 24834, layout: 23080 }` / `ALL_JS_SMOKE_CHECKS_PASSED`
   - Verified: flex reflow (`150` -> `100` for both `offsetWidth` and `getComputedStyle(el).width`), grid reflow (`30,0`), CSS custom property resolution (`rgb(1, 2, 3)`), `:root` matching, `createElementNS`, `localName`, `namespaceURI`, `attributes`, `DocumentFragment`, `getElementById` after fragment append, `nextSibling`/`previousSibling`, `contains`, `getElementsByTagName`, `MutationObserver`, `Element.prototype`, `window.scrollBy`, default `8px` `BODY` margin.

## Honest Remaining Blockers
- **TODO `#782`**:
  - `rt_secure_temp_dir` fails on Windows (`secure temporary directory creation failed`), blocking physical staging test 5 in `safe_extract_spec.spl` and `retained_zip64_extract_spec.spl`.
  - `retained_zip64_extract_spec.spl` hits `no match arm matched` under the Windows self-hosted `simple.exe` interpreter.
  - `crit_782_fullcli_live_extraction` still requires an admitted Stage-4 FullCLI and live GitHub Actions artifact acquisition.
  - Prebuilt `simple.exe test` hits `rc.71` `test_db_lane_main.spl: invalid operands for <=` after SCV cold-init scan.
- **TODO `#715`**:
  - `layout_readback_spec.spl` fails on the Windows self-hosted `simple.exe` interpreter in unowned `src/lib/gc_async_mut/gpu/browser_engine/html_tokenizer.spl:240:62` (`unresolved method call: slice (receiver kind array)`).
  - `test/03_system/feature/web_platform/effects/gui_effects_in_development_spec.spl` remains `@tag:in-development` pending full `BrowserSession` runtime execution.
- **TODO `#709`**:
  - `js_lib_gaps_spec.spl` hits `array index out of bounds` in its first test block on the Windows self-hosted `simple.exe` interpreter (previously 14/14 PASS on Linux `SEED_SIMPLE`).
  - `test/03_system/feature/js/libs/ui_libs_in_development_spec.spl` remains `@tag:in-development` pending full `BrowserSession` execution against the 5 real library fixtures (ReactDOM/Preact/jQuery/Vue/Alpine).
