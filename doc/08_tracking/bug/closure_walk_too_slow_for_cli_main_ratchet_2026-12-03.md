# Closure walk too slow for `src/app/cli/main.spl` and `bootstrap_main.spl` ratchets

**Date:** 2026-12-03
**Area:** compiler/driver closure walk (`src/compiler/80.driver/driver_entry_closure_core.spl`), seed interpreter
**Affects:** `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl` (only `default_composition` is ratcheted; `main.spl` ceiling 2217 and `bootstrap_main.spl` ceiling 1756 are not)
**Status:** fixed (scanner cost); ratchets for both CLI entries added (see "Resolution").

## Symptom

The same BFS used for `default_composition` (`driver_closure_import_specs_v1` +
`driver_resolve_closure_import_v1` + `driver_closure_native_owner_v1`) does not finish
for `src/app/cli/main.spl` or `src/app/cli/bootstrap_main.spl` in more than 15 minutes
under `simple-local-20261126.exe test <spec>`.

## Measurement (2026-12-03, worktree `work/dsl-plugin-closure-ratchet-full`)

Probe: the spec's `slim_closure` walk copied verbatim with `time_now_unix_micros()`
around each phase, entry `default_composition.spl`.

| phase | calls | total | per call | per walked file |
|---|---:|---:|---:|---:|
| `driver_closure_import_specs_v1` (+ importer module) | 26 | 539 ms | ~21 ms | ~21 ms |
| `driver_resolve_closure_import_v1` | 31 | 1276 ms | ~41 ms | ~49 ms |
| `driver_closure_native_owner_v1` | 31 | 7706 ms | ~249 ms | ~296 ms |

Result: 26 files, 0 unresolved. Whole spec run 40 s wall, of which ~30 s is
interpreter/test-runner startup and ~9.5 s is the walk.

Extrapolation (~365 ms per walked file, linear in file count since each unique file
is processed once):
- `bootstrap_main.spl`, 1,756 files: ~640 s walk (~11 min) plus startup.
- `main.spl`, 2,217 files: ~810 s walk (~14 min) plus startup.

This matches the observed ">15 min, no result" for both entries.

## Dominant cost

`driver_closure_native_owner_v1` is ~80% of the walk. Per call it runs
`_driver_file_natively_owns_v1`, which on the non-epoch path re-reads/scans the file via
`_driver_cached_entry_source_scan` and builds the full alias list through
`_driver_module_aliases_with_closure` -> `_driver_physical_module_identity`, which calls
`rt_path_absolute` (realpath FFI) and `host_is_windows_host()` on every call. The
redirect branch then may call `_driver_resolve_entry_import` (directory probing) and
the ownership check again.

Memoizing the walk per `(path, spelling)` does NOT help: the walk visits each unique
file once, so the per-unique-file owner cost is what scales.

## Proposed fix (not applied)

1. Memoize `_driver_physical_module_identity` (or `rt_path_absolute`) per path inside the
   driver for the life of a closure walk. This removes repeated realpath calls and is
   behaviour-preserving.
2. Replace the full alias construction in `_driver_alias_content_natively_owns_v1` with a
   module-name-only check (the owner test needs only whether `module_name` is among the
   alias names, not `SourceFile` records).
3. Only if (1)-(2) are insufficient: profile `_driver_cached_entry_source_scan` on the
   owner path, since it re-reads content that the import scan already loaded.
4. Re-measure with the probe above; target <= 60 ms per walked file so that
   `main.spl` finishes in ~2-3 min, then add the two `it` blocks (allowing exactly the 9
   `type_infer_types` specs in `30.types/type_infer/*.spl` by name, per
   `doc/10_metrics/perf/slim_core_closure_baseline_2026-12-02.md`).

Fix belongs in the driver helper; `test/01_unit/compiler/bootstrap/closure_walk_parity_spec.spl`
must stay green.

## Resolution (2026-12-03, commit 4698825d5bb)

The diagnosis above was wrong about the dominant cost. Solo probes of the hot helpers
(seed `simple-local-20261126.exe`, warm, 20 calls): `rt_path_absolute` ~0 ms,
`_driver_physical_module_identity` 2 ms, `_driver_module_aliases_with_closure` 2 ms,
`_driver_file_natively_owns_v1` / `driver_closure_native_owner_v1` 9 ms. The ~249 ms
"owner" cost was the FIRST (cold) `_driver_cached_entry_source_scan` of each file, which the
owner call happens to trigger: the interpreted per-byte `_driver_line_end` loop plus the
whole-file `_driver_triple_quote_byte_index_v1` scan (3 `byte_at` per byte), run by both the
import and sibling scanners (~10 ms per KB each). So memoizing the owner/identity lookups
would not have helped and was not done.

Fix (revised after review): the scanners keep the bounded forward cursor (no whole-file `split`, per 97ab4f2fdf7 and `check-entry-closure-streaming-lines-memory.shs`) but find the next newline with one native `index_of` and use cached per-needle native `index_of` searches (docstring delimiter, `use `, `import `, `from `, `export ` / `mod `, `Re-exported from`) to reject lines without allocating. A rejected line cannot change `in_doc`/`generated_owner`, so output is identical. Imports/siblings stop early once no needle remains.

| file | before imports/sibs | after |
|---|---|---|
| parser_types_expr.spl (40 KB) | 447 / 372 ms | 58 / 42 ms |
| module_lowering.spl (315 KB) | 3008 / 2596 ms | 440 / 322 ms |
| driver_entry_closure_core.spl (150 KB) | 1481 / 1253 ms | 185 / 137 ms |

Measured walks (two walkers running concurrently, loaded host): `bootstrap_main.spl` 1727 files /
345 s, `main.spl` 2003 files / 365 s, i.e. ~180 ms per file; each had exactly 1 unresolved
spelling (`type_infer_types`, de-duplicated by the walk's `dir|spelling` key). Remaining per-file
cost is mostly file read (~25 ms), resolve (~40 ms) and specs.

Dead helpers removed: `_driver_text_range_starts_with`, `_driver_triple_quote_byte_index_v1`, both `*_line_needs_materialization`. `check-entry-closure-streaming-lines-memory.shs` was pointing at `driver_source_loading.spl` and is retargeted to `driver_entry_closure_core.spl` (passes).

Gap analysis: `doc/10_metrics/perf/main_vs_bootstrap_closure_gap_2026-12-03.md`
(grouped from the ratchet spec walk dumps; helper script not kept).

## Addendum (2026-12-04, after review)

- The seed's `text.index_of` is BYTE-based while `len()`/`substring` are char-based; the first index_of cursor
  used `len()`/`substring` and silently dropped trailing lines of multi-byte files. Fixed with
  `byte_len()` bounds and `_driver_line_slice_v1` (byte->char conversion only on non-ASCII seed input).
  A miss returns -1 (not nil) on the seed; `_driver_line_end` handles both.
- Differential check: old scanners (copied from e8294b13a08) vs new over all 2027 files of the earlier
  main/bootstrap closures: identical import and sibling lists (0 differences).
- After rebase onto release/1.0.0 854093300ce the walks measure main 1851, bootstrap_main 1667
  (1 unresolved: `type_infer_types`); ceilings frozen there. The gap doc counts (2003/1727) are from the
  pre-rebase tree.
