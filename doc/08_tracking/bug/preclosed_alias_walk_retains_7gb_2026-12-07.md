# Preclosed alias walk retains ~7 GB per frontend child (2026-12-07)

Status: FIXED for the alias walk (this change). The 6 GB build-tree target is
NOT reached; see "What remains above 6 GB".

## Symptom

On the `compiler_cli_build` row route (`native-build --entry
src/app/cli/_CliMain/main_and_help.spl`, `SIMPLE_MIR_SHARDING=1`,
`SIMPLE_FILE_WORKERS=1`, core-c-bootstrap runtime) each frontend child sat at
~9 GB RSS before parsing started. R10 (`6c450209c1a`) shard 0 was at 9.8 GB at
94 s and ~12.3 GB when HIR began.

## Per-component breakdown (full-CLI closure, 4,275 sources -> 7,265 rows)

Measured with `SIMPLE_PHASE_RSS=1`. Before: stage2 `8952df706c026abe` (release
`75e9eec3053`). After: stage2 `61a7ac01d76b0873` (the same base plus this fix).

| phase line                     | before   | after    |
|--------------------------------|----------|----------|
| load_sources:seeded            | 652 MiB  | 652 MiB  |
| load_sources:bulk:done (walk)  | 7592 MiB | 1235 MiB |
| owner_copy:done                | 7997 MiB | 1772 MiB |
| fingerprint:start              | 9002 MiB | 2813 MiB |
| phase2:parse:start             | 9011 MiB | 2823 MiB |
| seeded -> bulk:done wall       | 42.5 s   | 25.1 s   |

Instrumented split of the walk (10,369 resolutions, 14.7M heap-registry objects):

| bucket                        | RSS    |
|-------------------------------|--------|
| import specs                  | 0.18 GB |
| `driver_library_mode_resolve_v1` (~385 objects retained per call) | 2.97 GB |
| `driver_library_mode_native_owner_v1` (5,528 calls, legacy disk-scan owner) | 1.78 GB |
| `_driver_resolve_entry_import` fallback | 1.16 GB |
| in-memory owner probe (already scoped, 8,874 calls) | 0.03 GB |

## Cause

`driver_preclosed_source_aliases_v1` ran every memo-missing resolution
unscoped. The resolver core has its own scratch scopes, but its preamble does
not: cache keys, checkout prefixes, trace text, and the legacy owner's
`_driver_cached_entry_source_scan`. Under the no-GC native runtime that
allocation is immortal. Reassigning the caches frees nothing, so the
allocation is only reclaimed if a scope covers it.

## Fix

`driver_preclosed_alias_resolve_miss_v1` runs the miss branch (resolve plus
owner selection) inside one transient scratch scope. It promotes only the
`[kind, physical-or-error, owner]` answer. Every write to the memo, row and
result containers stays in the caller. The helper runs unscoped in three cases:
- a scope is already open;
- `SIMPLE_HIR_CFG_SELECT=1` (the preprocessor memo would keep scope-owned text);
- the closure attribution ledger is recording.

Before the first scoped call the helper warms two process caches: `host_is_windows_host` and the cfg host-arch cache. On a non-Linux host without a target triple, a first fill inside the scope would hold released text. A failed pause or end panics. A failed promotion recomputes the answer unscoped.

Cost: while the scope is open, the resolver and scan caches are not published. The walk recomputes lookups that the old code cached, and later phases no longer inherit a cache the walk warmed. Measured on the rebased tree (alternating order, load ~13), the walk is still faster: base 48.3 / 44.9 s, fix 26.2 / 35.5 s.

The alias rows are identical: sha256 over (path, module_name, authored_path)
of all 7,265 rows is `ad56e874…` on both binaries at `75e9eec3053`, and `72ecbd2a…` on both after rebasing onto `fe44842ece2`.

Gate: `test/05_perf/compiler/driver/preclosed_alias_walk_rss_budget.shs`
(budget 1024 MiB). Base: `FAIL — growth 6940 MiB`. Fix: `PASS — 583 MiB`.

Pre-existing and unrelated: `preclosed_source_aliases_spec` example "replays
numbered monomorphize spellings" fails identically on base and fix.

## What remains above 6 GB

- **Retained HIR.** R10 grows ~4 MB per module in MIR shard 0, and the
  coordinator reports ~11 MB per module in the HIR warm-up worker after
  #15094. At 4,275 modules that is 17-47 GB, and it is the blocker. Promoted
  HIR is never freed; a store-then-project route is needed (parked in
  `hir_phase_rss_slope_retained_bodies_2026-11-19.md`).
- **Unexplained 1.0 GB** between `owner_copy:done` and `fingerprint:start`
  (~11 s); not yet attributed.
- **owner_copy** adds 0.5 GB (a content copy).
- **Repeated walk per child.** The shared alias index is published only when a
  HIR queue exists, so each MIR shard child redoes the walk. After this fix that
  is ~0.6 GB and 25 s per child, not 7 GB.

Projection for the full 4,275-module build per frontend child:
- before: ~9 GB floor + HIR;
- after: ~2.8 GB floor + HIR.

The process tree stays above 6 GB until the HIR retention is fixed.
