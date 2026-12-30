# stage4 deploy timeout blocks direct release-path guard

Date: 2026-07-08
Status: VERIFICATION_PENDING (2026-12-24, vpclean-l2). Missing: a finished Linux x86_64 Stage 4 deploy; see blk_vpl2_stage4_deploy_probe. Earlier: open
Owner: bootstrap/deploy lane

## Summary

The source fix for the CLI self-exec guard is present in `src/app/io/cli_ops.spl`:
`_cli_is_current_exe()` now compares candidates with `/proc/$PPID/exe` so the
shell helper checks the parent Simple process instead of `/bin/sh`.

The deployed `release/x86_64-unknown-linux-gnu/simple` binary still carries the
old code because the deploy rebuild did not finish.

## Reproduction

Direct release invocation crashes before user code:

```sh
SIMPLE_LIB=src release/x86_64-unknown-linux-gnu/simple run /tmp/simple_native_row_probe.spl --mode=interpreter --clean
```

GDB backtrace from the failing binary:

```text
startup.launch_metadata.startup_normalize_program_args
io___CliCommands__run_commands__cli_run_file
io___CliCommands__handler_commands__cli_handle_run
cli___CliMain__main
```

The same probe succeeds through `bin/simple` after source resolution because the
source-level guard returns no delegate driver.

## Deploy attempts

Both deploy attempts reached stage4 and failed to produce a new
`build/bootstrap/full/x86_64-unknown-linux-gnu/simple`:

- `sh scripts/bootstrap/bootstrap-from-scratch.sh --deploy --no-mcp --jobs=min`
  was terminated after roughly 30 minutes with the stage4 native-build worker
  still CPU-bound and no new output.
- `timeout --kill-after=10s 1800s sh scripts/bootstrap/bootstrap-from-scratch.sh --deploy --no-mcp --jobs=half`
  timed out after 30 minutes. Stage3 still failed with exit 139, the wrapper
  fell back to the seed for stage4, and the stage4 worker stayed CPU-bound
  without writing a new full CLI binary.

Worker stderr only reported:

```text
warning: failed to initialize runtime provider DynamicPath(".../src/compiler_rust/target/bootstrap"): load error: ... cannot read file data: Is a directory; falling back to static
```

## Impact

The source fix is synced, but direct `release/.../simple run ...` cannot be
claimed fixed until a bootstrap deploy completes and swaps in a rebuilt binary.

The CPU-SIMD evidence remains valid through `bin/simple`:
`doc/09_report/cpu_simd_engine2d_evidence_2026-07-08.md` reports
`native_simd_executed=true`, `native_simd_bit_exact=true`, and zero bitmap
mismatches on x86_64 AVX2.

## Next fix

Make stage4 deploy finish again before rechecking the direct release-path guard.
The likely first target is the stage3 exit 139 / stage4 seed fallback path; the
stage4 worker gives no useful diagnostics before timing out.

## 2026-11-11 addendum — P3 traverse lane ne1 verdict: BLOCKED (OPEN)

Source-side guard lineage verified present at the `origin/release/1.0.0` tip:
`_cli_is_current_exe()` / `_cli_driver_binary()` in `src/app/io/cli_ops.spl`
(:307, :351), with the in-process identity fix `0531ca8ce266`
(2026-07-25, "fix(cli): resolve exe identity in-process"), the self-delegation
guard `988368c9df12` (2026-08-17), and the plan record `a69881f3a8de`
confirming the restored in-process fix supersedes the original `$PPID`
shell-out this doc describes. The bug_db row note of 2026-11-09 agrees: the
source fix is present; what remains is a deploy/bootstrap run owned by the
phase runner.

Not verifiable in this lane: the defect is the stale DEPLOYED
`release/x86_64-unknown-linux-gnu/simple` binary, and this Windows worktree
carries no Linux release binary (`release/` holds only manifests). A swap
requires a full sanctioned bootstrap deploy (Linux host, cargo-built seed
rebuild + stage4), which is outside this lane's grant (no cargo/rustc) — and
per the 2026-11-03 perf-g01 note, stage4 gates now carry explicit
`run_timeout_kill` budgets (180..7200 s), so the 30-minute wall that caused
this timeout should no longer bite the same way.

Exact grant command (Linux host, fresh worktree on `origin/release/1.0.0`):

```sh
SIMPLE_NO_STUB_FALLBACK=1 sh scripts/bootstrap/bootstrap-from-scratch.sh --deploy --no-mcp --jobs=half
# then re-run the direct release-path probe:
SIMPLE_LIB=src release/x86_64-unknown-linux-gnu/simple run /tmp/simple_native_row_probe.spl --mode=interpreter --clean
```

Status stays OPEN until that deploy completes and the direct release-path
probe exits 0. Lane evidence: `build/review/p3fix-ne1-20261111.sdn` row 1.
