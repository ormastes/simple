# Windows Markdown discovery bypasses configured exclusions

- **Status:** FIXED (P2)

The real whole-Markdown baseline selected 19,409 files and started executing `doc/01_research/...`, although `config/sdoctest.sdn` already excludes that family. The owner stopped this invalid configured selection and retained its interruption receipt under `build/verify/windows-whole-tests-20261130/markdown-baseline/`. Failures in those excluded research files are not release assertion regressions and were not tagged as development cases.

The canonical `sdoctest.runner` imports `nogc_sync_mut.test_runner.sdoctest.discovery`. That discovery owner used raw `std.io_runtime.dir_walk` paths; Windows supplies backslashes, while the glob entrypoint split path and pattern only on `/`. This also breaks custom basename patterns. The app runner is a canonical facade; its compatibility discovery already uses the canonical directory facade.

The reviewed repair changes three existing owners:

- Canonical discovery uses `std.nogc_sync_mut.io.dir_ops.dir_walk`, which already returns canonical host paths.
- Canonical and app glob entrypoints pass path and pattern through existing `host_path_canonical` before splitting.

The shared facade caches its Windows decision and preserves path bytes off Windows, where a backslash is a valid filename character. Recursive glob and character-matching bodies, configured ignores, source lists, tags, flags, and public interfaces remain unchanged. No new ignore pattern or development tag was added.

The focused regression passed once on the actual Windows host: exit 0, five executed cases, five passes and zero failures, 59.5 seconds. Both glob entrypoints are exercised with slash paths and Windows-native path/pattern spellings. Nonignored guides, similarly prefixed research siblings, and custom basename controls remain correctly classified.

One real temporary tree is discovered exactly once through canonical production discovery. The regression loads the repository's actual ignore configuration, scopes those patterns beneath its private temporary root, and uses `guide-?.md` as the configured source pattern. Research and design Markdown are excluded, a too-long basename and non-Markdown file are rejected, and the one eligible guide remains selected.

Producer: lazy5 build `156d68b87ed07d900f0ee4b354a390bd0269d7aa838c8`, default Simple runner, interpreter mode, explicit `SIMPLE_BINARY`, no Rust runner override. Receipt: `build/verify/windows-whole-tests-20261130/md-ignore-paths/normalized-configured-selection.txt` and its log. MC/DC probes are unavailable on that seed. This establishes file-selection behavior; it does not claim that the full newly selected Markdown inventory has executed or that every host has been qualified.

Canonical documentization completed with one complete manual and zero stubs. The independent blocker-denying scan exited zero with a current mirror, 90/100 and zero blockers. Nonblocking findings include helper-delegated scenarios without explicit step calls, absent lifecycle artifacts for this focused repair, and intentional glob/test-path literals misclassified as missing lifecycle links. Those literals are matching inputs, not claimed research documents; no placeholder files or suppressions were added to satisfy the heuristic. The documented in-memory scorecard is 93/100; the final filesystem-aware scan records the additional fixture-path findings.

Per-bug provider input/output and cache-read/cache-create token counts are unavailable. Comparable cohort average and ratio are unavailable; no usage values were estimated.

close_evidence reproducer=test/01_unit/app/test_runner_new/sdoctest_windows_ignore_paths_spec.spl prevention=test/01_unit/app/test_runner_new/sdoctest_windows_glob_prevention_spec.spl

Verified 2026-12-12 on release/1.0.0: reproducer 5/5 PASS, prevention 3/3 PASS (Windows x86-64, interpreter).
