# workaround_store_git_ls_files_timeout_scv_admission_2026_11_09

**Status:** CLOSED (2026-12-17 linux_aarch64 verified)

P1. `src/app/bug/workaround_store.spl` ran `git ls-files --cached --others --exclude-standard -z` over the whole tree with a hard 30 s timeout and 16 MiB output bound. A case root with 123,624 untracked files under `build/scv` (no root .gitignore) took 11-45 s and ~16.3 MB, so native builds died with `workaround Git failed (-1): TIMEOUT 30000ms` -> `SCV-E-ADMISSION: git-event-refresh-failed`, blocking phase 3 stage2 case runs.

Fix: discovery (full scan and status) is scoped by pathspec to source suffixes and excludes build/, .simple/, .worktrees/ and vendor trees; timeout (default 120 s) and output bound (default 64 MiB) are overridable via SIMPLE_WORKAROUND_GIT_TIMEOUT_MS / SIMPLE_WORKAROUND_GIT_MAX_BYTES and the error names them.

Repro/prevention: `test/01_unit/app/bug/workaround_git_scope_spec.spl` (3/3 PASS) and `test/01_unit/app/bug/workaround_git_scope_prevention_spec.spl` (9/9 PASS).
Not done: SCV writing its cache inside the scanned root without an ignore entry (the store no longer cares).

## Verification 2026-12-17 (linux_aarch64)

- Updated stale unborn-HEAD expectation in `test/02_integration/app/bug_workaround_store_spec.spl` (`"workaround Git failed ("` -> `"invalid workaround Git HEAD"`, matching `ad50b7645d5` porcelain=v2 behavior) at source SHA `99899f38ec8ae0fde6e339895491330524008ce2`.
- Unit & integration specs (`bin/local/simple test --no-session-daemon --mode=interpreter`, seed digest `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`):
  - `test/01_unit/app/bug/workaround_git_scope_spec.spl`: 3/3 PASS
  - `test/01_unit/app/bug/workaround_git_scope_prevention_spec.spl`: 9/9 PASS
  - `test/01_unit/app/bug/workaround_merged_registry_spec.spl`: 7/7 PASS
  - `test/02_integration/app/bug_workaround_store_spec.spl`: 5/5 PASS
- Native ARM64 Stage 2 compile-link-run (`stage2-admitted-9320c88e/simple` digest `9320c88e3cd669a122f60fbd997181413d225cc8eec8faaf191cf55b0a6729ce`, `--runtime-bundle core-c-bootstrap --entry-closure`, 119 modules / 102 objects, 1042 FUNC symbols PASS `check-native-build-artifact-has-functions.shs`) over a 2000-file `build/scv/cache` untracked git fixture: `tracked_count=1 has_a=true`, `refresh full ok`, `refresh incr ok`, `EXEC5_RC=0`.
