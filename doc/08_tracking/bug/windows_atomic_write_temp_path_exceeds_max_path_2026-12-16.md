# Windows atomic-write temp path may exceed MAX_PATH, failing hirkey publication (P2, fixed)

**Status:** CLOSED (P2)

## Observed facts (Windows, 2026-12-16)
- Full debug-CLI `native-build`, cache dir `.../phased-selfhost/p5-debug-20261216/cli-debug/cache`, failed with
  `[hir-shard] failed shard=2/4 claimed=22 reason=HIR shard hirkey record publication failed`.
- The first worker failure blocked the ledger; every other worker then failed with `ledger-blocked`.
  Result: `failed_modules=1693`.
- Restarting with the same cache on a short `subst R:` drive got past the point where it failed.
  The build was not shown to complete.
- The ledger dir `C:/dev/lanes/rel100-bootstrap-closure-20261209/build/bootstrap-closure/5ffd7e98abf-20261209T142115Z/phased-selfhost/p5-debug-20261216/cli-debug/cache/hir/mir-queue-19332-0`
  is 171 characters (counted with `${#p}` in sh).

## Code (verified against release/1.0.0 a84d6ed9135)
- `native_file_worker_hirkey_publish_v1`: `src/compiler/80.driver/driver_build/native_file_worker_v1.spl:887`.
- Target `{queue}/{sha256_text(path)}.owner-hirkey`: same file, `:885`. The `.deps` record is published just
  before it (`:946-949`), and that publish succeeded.
- Written through `file_atomic_write`: `src/lib/nogc_sync_mut/io/file_ops.spl:417`. That goes through
  `file_atomic_write_encoded_text` (`file_ops.spl:312`); the hop from there to the C writer is not traced.
- The C writer in `src/runtime/runtime_native.c` builds `<path>.tmp.<pid>.<seq>` and opens it with `rt_crt_open`
  (`:21792-21796`, Windows branch). `seq` is a per-process counter (`:21722`).
- `rt_crt_open` is a narrow `_sopen_s` (`src/runtime/runtime_crt_file.h:13-26`): no wide path and no `\\?\`
  prefix. The rename at `:21876` is long-path capable, so the temp open is the only step that is not.
  No `longPathAware` manifest exists in `src`.

## Inference
- Not verified: that `{queue}` at `:885` is this ledger dir. If it is, the hirkey target is
  171 + `/` + 64 hex + `.owner-hirkey` = 249 characters. The temp path then adds `.tmp.` + a 5-digit pid + `.` +
  seq, which is 260 + seq digits, over the 259 usable characters.
- The matching `.deps` target is 241 characters, so its temp path is 252 + seq digits and stays under. That
  is consistent with the `.deps` publish succeeding.
- Why the failure came at `claimed=22` rather than on the first hirkey publish is not explained.

## Confirmation step
- Rerun with `SIMPLE_FILE_ATOMIC_WRITE_TRACE` (`runtime_native.c:21703`). It should report stage `temp-open`
  (`:21810`).

## Related
- `windows_native_incremental_cache_persist_path_too_long_2026-09-24` (fixed, Rust seed): the same class of
  problem on a different path.

## Possible fixes
- Use a `\\?\` wide path for long temp paths.
- Shorten the temp suffix.
- Shorten queue file names to a 16-hex sha prefix.

## Fix & Verification (2026-12-17, `8e8d57446731ea97046d83e4bf41b2511ab574b1`)
- **C Runtime root fix (`src/runtime/runtime_crt_file.h`):** Preserves `#if defined(_MSC_VER) || (defined(_WIN32) && defined(_UCRT))`, includes `"platform/runtime_win_long_path.h"`, widens UTF-8 paths via `rt_win_long_path_widen(path)`, converts ASCII open modes, and switches `rt_crt_open` (`_wsopen_s`), `rt_crt_fopen` (`_wfsopen`), `rt_crt_unlink` (`_wunlink`), and `rt_crt_rmdir` (`_wrmdir`) to wide UCRT calls preserving `errno` across `free(wide)` and failing closed with `EINVAL` on NULL/empty/invalid inputs (with `#elif defined(_WIN32)` wide CRT wrappers for non-UCRT MinGW).
- **Pure-Simple worker immediate fix (`src/compiler/80.driver/driver_build/native_file_worker_atomic_write.spl`, `src/compiler/80.driver/driver_build/native_file_worker_v1.spl`):** Added `native_file_worker_atomic_write_v1` / `native_file_worker_publish_with_short_stage_v1` / `native_file_worker_short_stage_path_v1` to stage via `{queue}/_s.<16-hex>` and `rename_path` (cleaning up `short_stage` via `file_delete` on failure) when `file_atomic_write(target, content)` fails on deep paths, and wired all 8 worker record publication sites in `native_file_worker_v1.spl` (preserving `error_reason_publish_v1`'s first-writer-wins guard).
- **Verification on `rc.71` (`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`):**
  - `test/01_unit/runtime/win_crt_open_long_path_spec.spl`: `1 passed, 0 failed` (compiles and runs `test/01_unit/runtime/win_crt_open_long_path_test.c` live on Windows for `>300`-char `.owner-hirkey.tmp.12345.22` paths and `EINVAL` NULL/empty checks).
  - `test/01_unit/compiler/driver/native_file_worker_long_path_hirkey_spec.spl`: `4 passed, 0 failed` (verifies short-stage fallback on 171-char queue / 249-char target + 15-char temp suffix = 264 chars, rename-failure cleanup, empty-queue fail-closed, and `native_file_worker_v1.spl` delegation).
  - **C Parity & Guards:** `clang -fsyntax-only` PASS, `clang-cl /nologo /Zs /std:c11 /utf-8` PASS, `sh test/01_unit/runtime/mingw_ucrt_runtime_compile_contract_test.shs` PASS (47 TUs), `sh scripts/audit/direct-env-runtime-guard.shs --working` & `--staged` PASS.
  - **Red/Green Mutations:** Reverting `rt_crt_open` to narrow `_sopen_s` caused `win_crt_open_long_path_spec.spl` to fail live (`0 passed, 1 failed`, `-1073740791`); disabling short-stage fallback in `native_file_worker_atomic_write.spl` caused `native_file_worker_long_path_hirkey_spec.spl` to fail (`0 passed, 1 failed`, `rc=1`). Both mutations reverted cleanly and re-verified GREEN.

## 2026-12-18 Lane W1 Windows Verification & Closure (`3f7adfedb100`)

- Re-verified on Windows x86_64 (`3f7adfedb100b27041366900dc95043c9b9836de`):
  - `test/01_unit/runtime/win_crt_open_long_path_spec.spl`: `1 passed, 0 failed` (`cargo-w1/debug/simple.exe run`, exit 0).
  - `test/01_unit/compiler/driver/native_file_worker_long_path_hirkey_spec.spl`: `4 passed, 0 failed` (`cargo-w1/debug/simple.exe run`, exit 0).
  - `test/01_unit/runtime/win_crt_open_long_path_test.c` compiled with `clang -std=c11`: `win-crt-open-long-path: PASS` (exit 0).
  - `sh test/01_unit/runtime/mingw_ucrt_runtime_compile_contract_test.shs`: PASS (47 TUs).
- Transitioned `fixed` -> `closed` with `close_evidence` pair verified.
