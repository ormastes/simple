# Directory alias provider omitted from admitted compiler snapshot

- **Status:** verification_pending (2026-12-23: the POSIX regression spec passes; a native build through the alias is not verified)
- **Issue:** https://github.com/ormastes/simple/issues/3319
- **Code:** `src/app/compiler_entrypoint/inventory_events.spl`, `src/app/compiler_entrypoint/source_authority.spl`
- **Spec:** `test/02_integration/app/compiler_inventory_directory_alias_spec.spl`

## Summary

An admitted source snapshot lacked the logical `src/app/t32_cli` children even
though `src/app/t32_cli` is a tracked mode-120000 directory alias. An external
alias inventory repair was authored with a real-Git lifecycle regression that
had never been executed.

## 2026-11-03 (lane-a6dffc9c) — first execution of the regression

Run with the seed: `bin/simple.exe run test/02_integration/app/compiler_inventory_directory_alias_spec.spl`.

1. **Spec defect fixed:** the fixture created an empty `test/` directory and
   passed `test` as a `--source` root. Git tracks no empty directory, so the cold
   acquire failed with `source-inventory-root-empty: requested --source root
   'test' has no .spl/simple.sdn rows` before reaching any alias logic. The
   fixture now writes `test/probe.spl` and `git add`s `test`.
2. **Remaining blocker (Windows host only):** after (1) the cold acquire fails
   with `snapshot-source-owner-mismatch`
   (`src/app/compiler_entrypoint/source_authority.spl:189`). On this host the
   fixture's `ln -s` (MSYS, no `winsymlinks`) creates a directory COPY, not a
   symlink, so git records ordinary files instead of a mode-120000 alias — the
   spec's own docstring says "POSIX real-Git". The result is not evidence about
   the alias provider either way.

Repro on Linux/macOS: run the spec above; it must PASS (verdict
`passed=1`). If it fails with `snapshot-source-owner-mismatch` on POSIX, the
cache-root comparison at `source_authority.spl:189` is the defect.

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `scv_directory_alias_snapshot.spl` fails on `rc.71` (`rt_mutex_new`); `@tag:unix` `compiler_inventory_directory_alias_spec.spl` requires POSIX host. Remains `verification_pending`.

## 2026-12-23 vpclean-ci

The POSIX regression spec `compiler_inventory_directory_alias_spec.spl` passes on
Linux aarch64 (seed, 1/1). What is left is a native build that imports a module
through `src/app/t32_cli`, with the fixture
`test/fixtures/repro/vpclean_ci/directory_alias_import.spl`.

Evidence: `doc/08_tracking/evidence/vpclean_ci_2026-12-23.md`.
