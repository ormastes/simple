# Warm discovery excludes directive-looking literals

- **Status:** FIXED (P2)

The captured cold f58 discovery contains 22889 paths. A real-TTL warm selection using a canonically refreshed copy selected 22881 and omitted exactly eight normal specs. Only 13 of 23227 metadata entries carry raw skip/pending flags. The cold path already uses a line-anchored `has_skip_directive` predicate, while the warm default path previously excluded raw substring flags directly.

The default fast branch now reads only those potentially excluded entries and applies the same existing private predicate. It uses the existing public `read_file_text_result` boundary so unreadable files produce a warning and remain runnable for an actual failure, rather than silently qualifying or disappearing. `--only-skipped` and raw metadata/getters remain unchanged; no schema, TTL, version, source admission, or full-scan behavior is altered.

Three real-file fixture cases passed: quoted/prose markers versus real anchored directives, existing only-skipped selection, and retained unreadable flagged paths. The first implementation attempt failed compilation because the legacy `file_read` facade returns text; no scenarios ran in that attempt. Using the existing result-returning reader resolved the callable contract without adding APIs or exporting private helpers.

The independent full cold oracle was reconstructed before the query from 22551 normal paths, 210 coverage rejections, 69 feature/platform gates and 59 QEMU paths. The QEMU subset was independently validated from the original index's 67 candidates using canonical mode classification, excluding eight non-host-mode paths. It was not reconstructed from the old warm result plus the eight missing paths.

One actual post-fix warm selection matched all 22889 independent cold paths: zero missing, zero extra and zero duplicates; all eight previously omitted paths were restored. Its canonically refreshed copy used real f58 data and the ordinary TTL. Refresh took 144.906s with peak RSS 459042816 bytes; selection took 265.812s with peak aggregate RSS 808017920 bytes and no guard hit. No test cases, original-cache writes, checkpoint writes or whole launch occurred in these inventory diagnostics.

Evidence is retained under `C:/dev/simple/build/verify/windows-whole-tests-20261130/warm-parity-repair/`: `fixed-comparison.sdn`, `independent-cold-all-22889.sdn`, and the actual fixed-selection logs/receipt. Qualified source SHA-256 is `10a70a0dfafe9c9f2c294989192e0b711357b39e1658587cc68df84dcbff3f85`. Cold RSS growth and native/MC/DC qualification remain outside this repair's claim.

## Verification 2026-12-07 (ARM64 Linux, goal-a2-8)

- Verified warm default discovery uses anchored `has_skip_directive` in `src/lib/nogc_sync_mut/test_runner/test_runner_files.spl:587-598`.
- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/lib/nogc_sync_mut/test_runner/warm_skip_directive_parity_spec.spl`: 3/3 PASS
  - `test/01_unit/lib/nogc_sync_mut/test_runner/warm_cold_skip_parity_spec.spl`: 1/1 PASS
