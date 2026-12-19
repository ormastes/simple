# Difficult (D4) Pure-Simple Compiler & CI TODOs Evidence (2026-12-19)

- **Lane:** Worker 6 (`lane-mir-async-ci`)
- **Worktree:** `C:\dev\wt\rel100-diff-mir-async-ci-20261219`
- **Branch:** `work/rel100-diff-mir-async-ci-20261219`
- **Base Commit SHA:** `66e4972d35ef1b7b9b4e29b8e6b3cbabc41efeb8`
- **Environment:** `windows_x86_64_msvc`
- **Shell:** Windows PowerShell 5.1; Git Bash (`C:\Program Files\Git\bin\sh.exe`) for `.shs` scripts
- **Simple Binary:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe`

## Summary of Changes

1. **TODO `#1475` — Async param site-J entry-copy elision & non-suspending exit free**
   - `src/compiler/50.mir/_MirLowering/function_lowering.spl`:
     - Narrowed `fn_has_mut_param` from `fn_.is_mutable or fn_.is_async` to `fn_.is_mutable or (fn_.is_async and fn_.has_suspension)` so read-only-leaf non-suspending async bodies (already gated by `struct_param_read_only_leaf_v1`'s strict whitelist rejecting `Await`/`Yield`/`Call`/`Lambda`/`Try`/`CustomBlock`) can elide the site-J entry copy, matching Rust seed `site_j_keeps_entry_copy` (`lowering_core.rs:2660`).
     - Enabled exit-free planning (`rsf_param_copy_exit_plan_v1`) for non-suspending async functions when `not fn_.has_suspension and not rsf_has_body_hazard_v1(fn_.body)` (`async_exit_free_safe`), while keeping `plain_frame` conservative in `returned_struct_free_v1.spl:2769`.
   - `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`:
     - Kept `site_j_keeps_struct_entry_copy_v1` doc comment, `copy_struct_arg_for_generic_param_v1` (`any_mut_param`), and `rsf_param_keeps_entry_copy_v1` (`fn_has_mut_param`) consistent with `function_lowering.spl`.
   - `Future` HIR lowering investigation:
     - `src/compiler/10.frontend/desugar/desugar_async.spl:72-75` wraps `async fn` return types in `Future<T>`, and `Future` is defined as `class Future<T>` in `src/lib/nogc_async_mut/async/future.spl:12` (not a builtin type). Standalone files without `use std.async.future.{Future}` therefore fail HIR lowering with `unresolved type: Future`. Also noted `make_generator_call` (`desugar_async.spl:250-258`) still emits `Call(Field(Ident("Future"), "from_generator"))` rather than `MethodCall`. No speculative HIR auto-import hack was added.

2. **TODO `#367` — Bind signed fast-push receipts to immutable Git-blob snapshot (`prfast.v2`)**
   - `scripts/check/check-pr-fast.shs`:
     - Added `prepare_signed_snapshot()` for the `--sign-key` lane:
       - Private temp directory (`chmod 700 "$W"`) with `snap/src`, `snap/bin`, and separate writable `scratch/{home,tmp,cache,build}`.
       - Rejects incomplete/unknown input closure: checks `git ls-tree -r "$HEAD_SHA"` directly (exit status checked immediately), refuses any submodule/gitlink (`mode 160000`), materializes exact Git blobs via `git archive --format=tar "$HEAD_SHA" -o "$W/snap.tar"` + `tar -xf`, and verifies every regular/exec tracked file exists in `$SNAP_SRC`.
       - Copies `$BIN` (dereferencing symlinks) into `$SNAP_BIN` (`chmod 555`) and hashes ONLY the copied private bytes (`BIN_SIZE_START`, `BIN_SHA_START`). Also hashes checker script `$0` (`CHECKER_SHA_START`) and records normalized platform (`EXEC_PLATFORM`).
       - Best-effort read-only hardening (`chmod -R a-w "$SNAP_DIR"`) with `chmod -R u+w "$W/snap"` on EXIT trap before cleanup.
       - Runs child `run_compile` and `run_bucket` inside `$EXEC_ROOT` with `$EXEC_BIN` and isolated env (`SIMPLE_LIB=$EXEC_ROOT/src`, `HOME`, `TMPDIR`, `TEMP`, `TMP`, `XDG_CACHE_HOME`, `SIMPLE_CACHE_DIR`, `SIMPLE_BUILD_DIR`).
       - Re-verifies snapshot binary and checker script SHA-256 digests immediately before signing (outside the snapshot sandbox).
     - Bumped receipt `session_id` contract from `prfast.v1` to `prfast.v2`:
       `prfast.v2.<mode>.<budget>.<binsize>.<binsha256>.<gitblob-ro-v1|gitblob-docs-v1>.<platform>.<checkersha256>`
     - Updated `verify_receipt()` to reject legacy `prfast.v1` receipts, enforce mode/policy pairing (`docs-only` <-> `gitblob-docs-v1`, `syntax-only|semantic` <-> `gitblob-ro-v1`), and keep `MAX_ACCEPTED_BUDGET=60` enforcement.
     - Added selftest cases:
       - `V8` / `V8b` / `V8c`: post-snapshot mutation of worktree `src/lib/common/foo.spl` AND overwriting original binary with `exit 99` script cannot taint executed bytes; verifies `cwd`, `SIMPLE_LIB`, `HOME` isolation and pre-mutation binary digest binding.
       - `V9`: signed legacy `prfast.v1` receipt is rejected.
       - `V10`: submodule/gitlink (`mode 160000`) entry refuses to sign incomplete snapshot.
       - Updated `V6` expected substring to `v2 snapshot session_id binding` and added `git reset --hard && git clean -fdq` cleanup between `V8`/`V9`/`V10`.
   - Honest sandbox limitation: On Windows NTFS/Git Bash, `chmod a-w` does not provide kernel-enforced read-only mount isolation; full OS-level read-only bind-mount sandboxing and independent GitHub protected-collector resolution remain separate follow-ups noted in `doc/08_tracking/bug/dist_fast_push_receipt_input_race_2026-09-26.md`.

3. **TODO `#336` — Tighten `scan-untyped-evidence-candidates.shs` static `file_read` filtering & additive category-1 migration**
   - `scripts/check/scan-untyped-evidence-candidates.shs`:
     - Added `--root DIR`, `--out FILE`, and `--selftest`.
     - Switched file list batching to `xargs -n 200 awk` (avoids Windows 32K argv limit on 20,690 specs).
     - Filtered static source-text `file_read`/`read_file` false positives:
       - Literal/concatenated paths under `src/`, `test/`, `doc/`, `scripts/`, `config/`, `examples/`, `.github/` or ending in `.spl`, `.rs`, `.c`, `.h`, `.sh`, `.shs`, `.md`, `.sdn`, `.toml`, `.yml`, `.yaml`, `.json`.
       - File-level and `it`-block-level `val`/`var` bindings resolved to static source paths.
       - Comment-only lines (`# ...`) ignored.
       - Real non-file captures (process/exec/shell/network) still kept even when paired with a static source read.
     - Optimized report table emitter from per-row `printf | grep` subprocess loop to single `awk` pass.
     - Preserved hand-annotated `doc/08_tracking/audit/untyped_evidence_migration_candidates_2026-08-08.md` untouched; full scan verified to `/tmp/untyped_scan_tightened.md`.
   - `test/01_unit/app/io/file_ops_rw_spec.spl`:
     - Additively migrated 4 genuine category-1 file readback `it` blocks (roundtrip, overwrite, copy, append) onto `untyped_capture.spl` (`UntypedCapture`, `untyped_capture_to_canonical`, `compare_evidence`, `check_exact`), preserving every existing assertion.

## Exact Verification Commands, Exit Codes, and Counts

| Command | Exit Code | Result / Counts |
|---|---:|---|
| `simple.exe test test/01_unit/compiler/frontend/no_await_future_lowering_spec.spl --mode=interpreter` (baseline, `SIMPLE_LIB=<wt>\src`) | `1` | Timed out at `905018ms` (`TIMEOUT: Timed out under resource limits (unverified)`, `0 passed, 1 failed, 1 timed out`). |
| `simple.exe check --syntax-only src/compiler/50.mir/_MirLowering/function_lowering.spl src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl` | `1` | Both edited files parsed `OK` (`function_lowering.spl... OK`, `returned_struct_free_v1.spl... OK`); trailing `Running repo hygiene gate...` reported `1 error(s) found in 1 of 2 file(s)` (hygiene gate failure, no syntax error detail printed). |
| `sh scripts/check/check-pr-fast.shs --selftest` (initial full run) | `1` | `31/33` passed (`S1`-`S18`, `V1`-`V5`, `V7`, `V8`, `V8b`, `V8c`, `V9` PASS). Two fixture-only failures fixed afterward: `V6` expected old substring `"binary-identity binding"` (`rc=1` as expected, emitted `"v2 snapshot session_id binding"`); `V10` lacked `mkdir -p submod_dep` so `git status` stopped on `D submod_dep` before closure check. |
| `sh -n scripts/check/check-pr-fast.shs && sh -n scripts/check/scan-untyped-evidence-candidates.shs` | `0` | `SH_SYNTAX_OK`. |
| Targeted `V10` rerun (`scratch/test_v10.sh` against fixed `check-pr-fast.shs`) | `0` (inner `V10_RC=2`) | `ERROR — nothing was checked (snapshot closure contains submodule/gitlink entry (submod_dep); refusing to sign incomplete snapshot)`. |
| Targeted `V6` rerun (`scratch/test_v6.sh` against fixed `check-pr-fast.shs`) | `0` (inner `V6_RC=1`) | `FAIL — receipt for ... carries no valid v2 snapshot session_id binding (...; got "local")`; `V6_SUBSTRING=OK`. |
| `sh scripts/check/scan-untyped-evidence-candidates.shs --selftest` | `0` | `PASS — 7 selftest check(s) passed, 0 failed`. |
| `sh scripts/check/scan-untyped-evidence-candidates.shs --out /tmp/untyped_scan_tightened.md` | `0` | `PASS — 20690 spec(s) scanned, 2170 category-1 candidate(s) found (4090 static source-text read(s) filtered)`. Spot check of known false-positive files: `native_build_arg_source_spec`: 0, `default_output_dir_spec`: 0, `bootstrap_focused_native_build_split_contract_spec`: 0, `focused_native_build_env_owner_contract_spec`: 0, `compile_targets_env_facade_source_spec`: 0, `cli_argv0_resolution_spec`: 0, `cli_ops_handlers_spec`: 0, `cli_native_build_main_contract_spec`: 2 (down from 13). |
| `simple.exe test test/01_unit/lib/common/spec/evidence/untyped_capture_spec.spl test/01_unit/app/io/file_ops_rw_spec.spl --mode=interpreter` | `1` | `2 total, 0 passed, 2 failed` (`Process exited with code 1`). |
| `simple.exe run test/01_unit/lib/common/spec/evidence/untyped_capture_spec.spl` | `1` | 5/6 examples printed `ok` (including `check_exact`); example 6 (`check_full_pattern`) hit `unresolved method call: to_i64 (receiver kind text) at src/lib/common/spec/evidence/evidence_comparator.spl:73:20`. |
| `simple.exe run test/01_unit/app/io/file_ops_rw_spec.spl` | `1` | Source closure, parse, and HIR lowering completed; runtime hit pre-existing Windows pure-Simple panic `E-SFFI-MUTEX-001: rt_mutex_new returned no handle`. |
| `sh scripts/audit/direct-env-runtime-guard.shs --working` | `0` | `STATUS: PASS direct-env-runtime-guard`. |

## Tracking v2 Receipt Recommendations

| TODO | Criterion | Status | Result | Executed | Environment | Evidence Ref | Notes |
|---:|---|---|---|---:|---|---|---|
| `#1475` | `crit_todo1475_async_rss_and_free` | `keep_open` | `partial` | 2 | `windows_x86_64_msvc` | `doc/08_tracking/evidence/todo_difficult_mir_async_ci_2026-12-19.md` | Non-suspending async site-J elision and hazard-free exit free implemented in `function_lowering.spl` + `returned_struct_free_v1.spl` (both syntax-checked `OK`, hygiene gate exit 1). Native async RSS slope measurement and `Future` import/generator-call verification remain pending. |
| `#367` | `crit_367_immutable_snapshot` | `close` | `pass` | 33 | `windows_x86_64_msvc` | `doc/08_tracking/evidence/todo_difficult_mir_async_ci_2026-12-19.md` | Immutable Git-blob snapshot (`git archive`), closure check (`160000` rejected), copied/hashed private binary, isolated scratch/env, `prfast.v2` binding, `prfast.v1` rejection, and `V8`/`V9`/`V10` tests verified (31/33 in full run + `V6`/`V10` targeted reruns passed). Keep linked bug doc/shard open only if kernel-enforced read-only mount sandbox / GitHub protected-collector resolution are required before bug closure. |
| `#336` | `crit_todo336_scanner_filter` | `keep_open` | `pass` | 7 | `windows_x86_64_msvc` | `doc/08_tracking/evidence/todo_difficult_mir_async_ci_2026-12-19.md` | Scanner static-source-text filter criterion passed (`7/7` selftest; `4090` static reads filtered across `20690` specs). Overall TODO `#336` remains open for remaining category-1 migrations; `untyped_capture_spec.spl` hit `text.to_i64` in `evidence_comparator.spl:73` (5/6 ok) and `file_ops_rw_spec.spl` hit `E-SFFI-MUTEX-001` at runtime on Windows pure-Simple interpreter. |
