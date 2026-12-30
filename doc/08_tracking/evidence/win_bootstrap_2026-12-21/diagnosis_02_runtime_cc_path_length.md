# Diagnosis 02 — Stage 2 sanity runtime-cc spawn refusal (path length)

Date: 2026-12-21 (lane wb-a). Stage: Phase 2 sanity admission (after a fully
successful P2 compile).

## What succeeded first

- Rust seed (P1): cargo build completed, `event=step name=cargo-build-or-skip
  elapsed_s=1067` (~18 min); authority froze an immutable generation
  (`af2d14425a...`) and junctioned `src/compiler_rust/target/bootstrap`.
- Stage 2 compile: **1832 modules, 0 failed** (`stage2-native-build.log`:
  "Build complete: 1832 compiled, 0 cached, 0 failed").
- `version` sanity: PASS (`Simple v1.0.0-rc.1`).

## Exact failure

`p2_build.log`:

```
error: sanity FAIL - frontend smoke exited 1 (bootstrap-mode pass: 0)
bootstrap-sanity-error: version_status=0 ... frontend_status=1 candidate_unchanged=true
runtime-cc: Windows owned redirected spawn refused for D:/dev/.../stage2-native-cache/rt-obj/runtime-win-batch--5cefd.../tu_0.i.13452.0.pre.log (Windows owner requires absolute stream paths); refusing unowned cmd.exe fallback
error: LLVM native linking failed: Runtime compilation failed: Failed to preprocess runtime_native.c
error: Stage 2 bootstrap compiler sanity failed
VERDICT — ABORTED: stage=stage2 exit=1
```

The rejected Stage 2 binary is preserved at
`build/bootstrap/stage2/x86_64-pc-windows-gnu/simple.exe.rejected`.

## Root cause (with evidence)

The sanity probe links `p2_add.spl`, whose link step preprocesses
`runtime_native.c` through `runtime_cc`'s Windows owned redirected spawn:
`windows_redirected_spawn_checked_with_memory(cc, argv, log, log + ".err", ...)`
(`src/lib/nogc_sync_mut/io/windows_redirected_process.spl:98`). Each stream path
is normalized with `host_path_native`, whose `_host_long_path`
(`src/lib/common/fs/host_path.spl:243`) prefixes **`\\?\`** onto any native path
longer than 247 chars. Request validation
(`windows_process_request_valid_v1`, `src/lib/nogc_sync_mut/io/windows_process_owner.spl:170`)
then rejects the prefixed path because `windows_process_path_valid_v1`
(`src/lib/nogc_sync_mut/io/windows_process_text.spl:126`) requires a drive
letter at index 0 and never accepts the `\\?\` extended-length prefix.

Measured lengths for this worktree root
(`D:\dev\simple\.claude\worktrees\wb-a`, 31 chars):

- stdout `tu_0.i.13452.0.pre.log` = **246** chars -> under 247, kept plain.
- stderr `tu_0.i.13452.0.pre.log.err` = **250** chars -> over 247, becomes
  `\\?\D:\...` -> validation fails -> fail-closed refusal.

So the sanity link fails purely because the checkout root is deep enough that
stderr's `+.err` suffix crosses the 247-char `_host_long_path` ceiling, and the
extended-length form is not un-prefixed (or accepted) at the Windows process
owner boundary. This is a genuine code defect: `_host_long_path`'s `\\?\`
output is not consumable by `windows_process_request_valid_v1`. On a typical
shorter checkout (e.g. `D:\wb` = 215/219 chars) both streams stay plain and the
validation passes.

## Fix applied (environment workaround, not a code change)

Created a detached worktree at the short root `D:/wb` (same commit
`11b7b533d0ef`), pre-materialized the identical pinned archive, and copied the
P1/P2 caches (`build/`, `.simple/storage`) from the deep worktree so the seed
and the 1832-module compile are reused instead of rebuilt. The tracked branch
worktree `wb-a` remains the git home for evidence and todo_db edits.

## Follow-up bug to file

`windows_process_request_valid_v1` / `windows_process_path_valid_v1` should
accept the `\\?\` extended-length prefix (strip it before the drive-letter
check), or `_host_long_path` output should be reversed before request
validation. Until then, Windows bootstrap checkouts deeper than ~31 chars hit
this at the Stage 2 sanity link.
