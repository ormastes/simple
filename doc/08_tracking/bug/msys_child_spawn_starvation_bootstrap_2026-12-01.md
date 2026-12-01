# MSYS child-spawn starvation aborts the Windows bootstrap before Stage 2

- Status: verification-pending (tagged workaround landed; root cause not fixed)
- Found: 2026-11-30 / 2026-12-01 (lane rbnative-1, release/1.0.0 `75a58639853`)
- Severity: blocks every Windows `--full-bootstrap` run on a loaded host
- Repro: run `sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2 --jobs=20`
  on the shared Windows host while ~280-570 other MSYS/Git-Bash processes are live.

## Observed
1. 2026-11-30 19:38, ~570 host processes:
   `portable-process-lock.shs: fork: Cannot allocate memory` (MSYS `CreateProcessW ... errno 12`),
   `VERDICT — ABORTED: stage=fingerprint exit=254`.
2. 2026-12-01, ~281 host processes, `--jobs=20`, 23 GiB free disk:
   `cygpath (126072) child_copy: cygheap read copy failed ... Win32 error 299`, then
   `MaterializerApi.ProbeTarget ... The path is not of a legal form`,
   `materialize-symlinks-windows: FAIL (target path predicate: .codex/commands/coding.md)`,
   `VERDICT — ABORTED: stage=starting exit=1`.

Both are the MSYS runtime failing to spawn a child under memory/commit pressure,
not a source or bootstrap-logic defect. `--jobs` does not help: both failures
happen before any parallel work starts.

## Cause (case 2)
`to_win_path()` in `scripts/setup/materialize-symlinks-windows.shs` ran
`cygpath -w` once. When the spawn failed, its empty stdout became the
PowerShell `ProbeTarget` argument and the whole materializer failed closed.

## Workaround (tagged)
`# WORKAROUND(host-spawn-starvation, bug msys_child_spawn_starvation_bootstrap_2026-12-01)`
in `to_win_path()`: at most 3 attempts with a 1s then 2s backoff. An attempt
counts only when the exit is 0 and stdout is not empty. After 3 failures it
returns 1, so the caller fails closed exactly as before. Guarded by
`sh scripts/check/check-materializer-cygpath-retry.shs`. It extracts the real
function body and drives it with a fake `cygpath` in three cases: success on the
first call, failure twice then success, and persistent failure with the cap
asserted at 3 calls.

## Not covered
Case 1 (`fork` ENOMEM inside `portable-process-lock.shs`) has no retry. Only
the cygpath spawn was approved for a workaround.

## Removal condition
Remove the workaround when spawn starvation is fixed at its source. That means
either bootstrap preflight refusing to start below a free-commit/process
threshold, or the host concurrency budget holding enough headroom for MSYS
children. Then delete the retry loop and its check, and close this bug.

## Review notes (Fable, 2026-12-01)
- "Fails closed" is at function level only: `export X="$(to_win_path ...)"` callers
  (materialize-symlinks-windows.shs ~:1389-1392) discard the exit status, so after an
  exhausted retry the empty string still reaches PowerShell, and the ProbeTarget
  rejection is what aborts. That behaviour predates this workaround and is out of scope.
- `MATERIALIZER_SPAWN_RETRY_SLEEP` exists only for the fixture; remove it with the workaround.
