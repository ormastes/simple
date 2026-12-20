# traceability config capture requires POSIX `find`, so it cannot run on Windows

Status: RESOLVED (verified on Windows 11; portable pure-Simple directory walk in `capture_walk_v1`). The
`traceability` CLI exited 2 ("Cannot establish configuration presence") on any
Windows scan because `capture_walk_v1` shelled out to GNU/POSIX `find`.

## Evidence

```
mkdir %TEMP%\trace_repro && cd %TEMP%\trace_repro
simple run src/app/traceability/main.spl --log-mode=json .
# exit 2; structural_report_v1 emits
#   TRC-CONFIG-CAPTURE ... "Cannot establish configuration presence"
```

Creating `%TEMP%\trace_repro\.git` does not change the outcome (still exit 2),
so the failure is not "missing repo root".

`src/app/traceability/capture_v1.spl` enumerated the configuration root
with `capture_walk_v1(".", ["-maxdepth", "1", "-name", "config"], ...)` and
source/test/doc roots with `capture_walk_v1(path, [], ...)`. Those calls
previously spawned `find -P ... -print0` via `process_run_bounded`; on a native
Windows host there is no GNU `find`, so the walk returned `Err` and mapped it
to `capture_issue_v1("TRC-CONFIG-CAPTURE", "", "Cannot establish configuration
presence", ...)`, forcing `exit_code: 2, qualification: incomplete`.

## Cause and scope

The traceability capture path shelled out to POSIX `find` for directory
enumeration instead of using a host-portable directory API. Any Windows run —
including scanning an empty fixture workspace — took the config-capture error
branch. An audit of `src/app/traceability/` confirmed `capture_walk_v1` in
`src/app/traceability/capture_v1.spl` was the only `find` shell-out in the
traceability app.

## Fix details

- Replaced the `process_run_bounded("find", ...)` shell-out in
  `src/app/traceability/capture_v1.spl` (`capture_walk_v1`, now `pub fn`) with
  a host-portable pure-Simple iterative directory walk using:
  - `std.nogc_sync_mut.io_runtime.dir_list_optional` (distinguishes an empty
    directory `Some([])` from missing/unreadable failure `None`),
  - `std.nogc_sync_mut.io.dir_ops.dir_is_real_no_follow` and
    `std.nogc_sync_mut.io.file_ops.file_is_regular_no_follow` (preserves `find -P`
    no-follow symlink/reparse handling),
  - `std.nogc_sync_mut.fs.host_path.host_path_canonical` (normalizes `\` -> `/`
    on Windows while leaving POSIX paths intact),
  - `std.nogc_sync_mut.glob.glob_match` (`-name` glob matching on basenames).
- Preserved caller flag and budget semantics: `-maxdepth`, `-mindepth`, `-name`
  patterns, `-type f`/`d`, root/relative `/` normalization, deterministic sorted
  output order, UTF-8/NUL validation, `max_files` / `max_walk_bytes` /
  `max_capture_ms` bounds, and fail-closed errors on missing/unreadable roots
  or unsupported flags.
- Added unit spec `test/01_unit/app/traceability/capture_walk_portable_spec.spl`
  covering empty workspace, `-maxdepth`, `-mindepth`, `-name` globs, `-type f`/`d`,
  nested directories, path normalization, and fail-closed error/budget cases.

## Verification (2026-12-18, Windows 11)

- `sh scripts/audit/direct-env-runtime-guard.shs --staged`: `STATUS: PASS direct-env-runtime-guard`.
- `test/01_unit/app/traceability/capture_walk_portable_spec.spl` (`--mode=interpreter`): **6 total, 6 passed, 0 failed**.
- Standalone CLI on Windows:
  - `simple.exe src\app\traceability\main.spl test/fixtures/traceability_sdn/empty`: `exit_code: 0`, `snapshot.complete: true` (`diagnostics: []`, `EXIT1=0`).
  - Temp workspace (`%TEMP%\trace_repro_check_*` with `src/`): `simple.exe ...\src\app\traceability\main.spl src`: `exit_code: 0`, `snapshot.complete: true` (`diagnostics: []`, `EXIT2=0`).
- Pre-existing unrelated spec notes on Windows:
  - `test/01_unit/app/traceability/traceability_nul_fixture_spec.spl`: 1 passed, 2 failed (unrelated pre-existing UTF-8 char-vs-byte slice in `trace_capture_enumeration_v1` on `"test/λ..."`).
  - `test/03_system/app/traceability/feature/traceability_capture_limits_spec.spl`: 4 passed, 2 failed (line 108 in the test itself calls `process_run_bounded("find", ...)` directly on Windows).
  - `test/03_system/app/traceability/feature/traceability_sdn_spec.spl`: requires harness env vars (`SIMPLE_TRACE_TEST_BINARY` set to a non-seed binary, `SIMPLE_TRACE_TEST_ROOT`, `SIMPLE_TRACE_TEST_ENTRY_KIND`).
