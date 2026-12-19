# SCV fast-import optional trailing LF after `data <n>` terminated commit blocks early

- **ID:** `scv_fast_import_optional_data_lf_ends_commit_2026-12-19`
- **Severity:** P2
- **Status:** CLOSED
- **Owner:** `src/compiler/80.driver/scv/fast_import_format.spl`, `src/compiler/80.driver/scv/fast_import.spl`

## Root Cause & Fix Summary

Git's `fast-import` stream grammar allows an optional trailing `LF` after counted `data <n> LF <raw>` payloads. Both SCV's fast-import importer and public-export stream verifier stopped at `data_end` without consuming the optional `LF`, causing the `LF` to be parsed as an empty commit-terminator line so following `M`/`D`/`R`/`C` file commands failed with `file command outside commit`. In addition, the importer previously accepted unsafe `from`/`merge refs/heads/<branch>` parent refs. Fixed in PR #18468 (`b1d41339f0a`) via `scv_fast_import_after_data` and `scv_fast_import_parent_ref_error`.

## 2026-12-19 Verification & Closure (L1-ci-scripts, `linux_aarch64_thor`)

- **Status:** `CLOSED` (`disposition=fixed` at `5e148303bae56e4b7d2a67a10274367f72cb6ee9`, host Git `2.43.0`).
- `SIMPLE_BINARY=/home/yoon/dev/simple/bin/local/simple SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/02_integration/app/scv_fast_import_safety_spec.spl --mode=interpreter`: `5 total, 5 passed, 0 failed` (`rc=0`, unaffected by Git 2.43.0 `--no-lazy-fetch`).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/lib/scv/fast_import_optional_lf_parent_ref_spec.spl --mode=interpreter`: `3 total, 3 passed, 0 failed` (`rc=0`).
