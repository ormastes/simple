# TODO 1331 / gate_oracle_soundness_census_2026-08-11 — Advisory C Contract Triage Evidence

- **Date:** 2026-12-19
- **Host:** Windows 10 (MINGW64_NT-10.0-26300, Git Bash/MSYS), worktree `D:/dev/simple/.claude/worktrees/todo-orcl`
- **Base:** `origin/release/1.0.0` @ `881896420ec`
- **Lane:** `work/todo-gate-oracle-census-triage`
- **Tools:** `awk` (MSYS), `clang` (C:\llvm\install\bin\clang), `find`, `nm`; **no `bin/simple`** (census machinery re-derived with POSIX sh + awk + clang only)

## Census machinery

The "109 rejected + 29 untested advisory C contracts" in the todo row come from
`scripts/check/check-rt-c-contract-compile.shs` (awk `MODE=contract` in
`scripts/check/lib/rt-scan.awk`), run report-only under
`scripts/check/run-rt-map-checks.shs`. Blocking companions:
`check-rt-pointer-ref-map.shs` (SRT004/SRT003/SNULL) and `check-rt-host-map.shs`.

## Live inventory on this host (2026-12-19, clang, before repairs)

| Check | Result |
|---|---|
| `check-rt-c-contract-compile.shs --root . --cc clang` | `RT_C_CONTRACT_COMPILE tus=3 spl_records=6113 rows=691 compile=PASS:552/FAIL:107/UNTESTED:32 link=UNTESTED` (rc 0, report only) |
| `check-rt-pointer-ref-map.shs --root .` | `FAIL — 356 edge(s) checked, 2 finding(s)` (rc 1) |
| `check-rt-host-map.shs --root .` | `PASS — 1005 edge(s) over 4 hosts, 0 new gap(s), simpleos UNKNOWN` (rc 0) |

FAIL bucket (all `reason=prototype-rejected`): 107 rows / 91 unique symbols.

- 36 rows: symbols listed in `src/compiler/50.mir/text_extern_abi.spl`
  (split-text registry). Reproduced example: probe generates
  `int64_t rt_crc32_text(const unsigned char*, unsigned long long);` while
  `src/runtime/runtime.h:2112` declares
  `int64_t rt_crc32_text(const char*, int64_t);` — a spelling-level
  `conflicting types` diagnostic for an ABI-identical (ptr,len) pair.
  A blanket header churn would mask genuine `const char*` NUL-termination
  questions (the reason the `rt_db_*` family was moved off c_char), so this
  bucket needs a per-family owner policy, not a scripted rewrite.
- 71 rows: non-registry symbols, dominated by genuine ABI-shape questions:
  `rt_linux_group_*_v2/v3` stream family (18 rows) absent from the hand-kept
  split registry; `rt_process_observation_v4/v5/v6` + `rt_process_owned_v3`
  `_value` text family (~22 rows); engine2d SIMD span family (14 rows,
  `[u8]`-span vs C shape); `rt_simd_*` Vec4f/u64x4 by-value vs tagged-word
  (8 rows); `rt_file_append` spl `-> void` vs C `int` return (genuine
  return-type mismatch) plus `rt_file_write`/`rt_file_read_text_raw`/
  `rt_file_read_regular_no_follow_bounded_raw`; `rt_hex_to_wire`/
  `rt_wire_to_hex`/`rt_base64url_encode`/`rt_rsa_decrypt` cstr-vs-(ptr,len)
  semantics; `rt_db_bitmap_*` (3); `rt_linux_group_collect_v1`/`poll_v1`;
  `rt_remove`.

UNTESTED bucket (32 rows): 25 bare generic `T`/`TPayload` (`rt_enum_*`,
`rt_value_as_int` — scanner cannot map uninstantiated generics), 1 `T?`
(`rt_enum_new`), 1 generic `D` (`rt_array_bytes_validate`), 3 tuple/array
return shapes (`rt_process_*_value`), 2 `not-defined-on-host`
(`rt_process_pin_executable`, `rt_array_bytes_copy_checked` — Linux/arch-gated
providers on a Windows host; UNTESTED-not-PASS is the correct verdict).

## Repairs applied this lane (3)

1. **`scripts/lib/host.shs:130`** — `_host_set_raw_os_label` returns early when
   `SIMPLE_HOST_OS` is set, leaving `_host_v_uname_s` unset; `host_unsupported`
   then aborted callers under `set -u` (`line 130: _host_v_uname_s: unbound
   variable`, rc 127). Reproduced on this host before the fix; after the fix
   (`_host_unsup_uname=${_host_v_uname_s:-}`) the same call prints
   `host.shs: TESTFEATURE is not supported on windows (unknown)` and returns 3.
   This was a named TODO-1331 blocker (final13 `s11-pass`/`s11-fail-arm64`).
2. **`scripts/check/lib/rt-scan.awk` `classify()`** — RE_NR2 matched any
   ternary with a `: 0` arm anywhere in a return statement, so a
   `SIMPLE_RT_NONNULL`-wrapped return whose *argument* contained
   `found ? 32 : 0` (`rt_process_observation_v4_cwd_digest_value`, win32 impl)
   was classified `nil` and reported as an SRT004 nil mismatch. Reordered so
   an all-`SIMPLE_RT_NONNULL`-wrapped body (which aborts on NULL at runtime)
   classifies `enforced` before the nil patterns; bare `return NULL;` bodies
   still classify `nil`.
   Receipt: pointer map live scan 356 edges went from `2 finding(s)` to
   `1 finding(s)`; `enforced` 9 → 10. The remaining finding
   (`rt_mlkem_ntt_simd_batch`, literal `return NULL;` + OOM-able helpers vs
   spl `-> [i64]`) is genuine and dispositioned to the runtime owner.
3. **`scripts/check/check-rt-c-contract-compile.shs --selftest`** — the
   `rt_win_only` fixture expectation hardcoded `UNTESTED not-defined-on-host`,
   which is only true off `_WIN32`; on this host clang defines `_WIN32` and the
   correct verdict is `PASS compiles-with-prototype`. Expectation is now
   host-conditional via `uname -s` (MINGW*/MSYS*/CYGWIN*/Windows_NT* → PASS).
   Selftest: was `ERROR — selftest 1 failure(s)` (rc 1), now
   `PASS — selftest: ...` (rc 0). No weakening: the POSIX expectation is
   unchanged.

## Verification

- `sh -n` clean on both edited `.shs`; awk parses `rt-scan.awk`.
- `check-rt-c-contract-compile.shs --selftest` → PASS (rc 0).
- `check-rt-pointer-ref-map.shs --selftest` → PASS (rc 0).
- `check-rt-host-map.shs --selftest` → PASS (rc 0; one UNTESTED symlink fixture,
  Windows symlink privilege unavailable — host limitation, not a failure).
- `test/01_unit/scripts/gate_oracle_verdicts_final13_test.shs` on this host:
  57/58 both before and after the host.shs fix; the single failure is
  `s1-pass` blocked by Windows symlink privilege (`ERROR — nothing was checked
  (host_symlink failed)`, rc 2) — a host limitation, not a script defect. The
  s11 cases that aborted via host.shs:130 under `SIMPLE_HOST_OS=windows` now
  pass; the host.shs repair itself is verified by the direct before/after
  reproduction above (rc 127 unbound-variable abort → clean rc=3 message).
- `test/01_unit/scripts/rt_map_gates_shs_test.shs` — see PR body for result.
- `git diff --check` clean.

## Honest host limitations

- No `bin/simple` on this host: `.spl` spec suites
  (`rt_pointer_ref_map_spec.spl`, `heavy_work_preflight_spec.spl`, seed-parity
  specs) could not be re-run; repairs above are shell/awk-level and verified
  with the hermetic selftests.
- `check-webgpu-runtime-export-ownership.shs` live FAIL (negative control
  missed `rt_webgpu_present`, rc 1) and overall `link=UNTESTED` remain blocked
  on a full Linux/GPU toolchain host.
- Windows symlink privilege blocks the final13 `s1-pass` fixture; defect-free
  scripts, host limitation only.
- Row stays **open**: 107 FAIL + 32 UNTESTED advisory rows (see dispositions in
  the shard investigation log) plus TODO-1277 unwired debt remain.
