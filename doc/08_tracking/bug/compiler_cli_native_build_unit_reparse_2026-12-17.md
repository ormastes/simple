# Compiler-CLI native-build: per-unit time grows with the closure (HIR typecheck re-registers the project per target)

- **Date:** 2026-12-17
- **Status:** fix-implemented-verification-pending (source fix on
  `work/native-build-unit-reparse-20261217`; the driver is compiled into
  Stage 2, so the real row needs a Stage 2 rebuild)
- **Severity:** P1 (`compiler_cli_build` row times out at 14,400 s while still
  progressing)
- **Lane:** Stage 2 `native-build src/app/cli/_CliMain/main_and_help.spl
  --entry-closure --low-memory --mode dynload`, file-worker units, aarch64
- **Evidence:** boot-s6 `stage2-compiler-tests/.../verification/logs/compiler_cli_build.log`
  (binary `d562b7826cb3`). Companion: `compiler_cli_native_build_worker_spab_decode_rss_2026-12-17.md`.

## Where the late-unit time goes

The two workers' `[build] phase=hir` lines interleave. Split by `elapsed_ms`
continuity, then grouped per module: a unit **target** prints three rows
(shard lowering, reload, done) and a non-target prints two (load, done).

Late unit `h12` (481-module MIR closure, `hir-cache hits=1827..1876`), per
worker:

| term | worker 0 | worker 1 |
|---|---|---|
| HIR phase total | 1084 s | 901 s |
| target after-load tail (typecheck receipt) | 313 s | 225 s |
| target shard lowering + reload | 166 s | 152 s |
| non-target loads (interface HIR from cache) | 528 s | 516 s |
| non-target after-load tail | 76 s | 7 s |

Target after-load tail across the whole run, by `cached` (= modules loaded
so far in the unit):

| cached | targets | avg tail |
|---|---|---|
| 0-249 | 710 | 0.37 s |
| 250-499 | 604 | 1.7 s |
| 500-749 | 213 | 2.5 s |
| 750-999 | 214 | 4.5 s |
| 1000-1249 | 97 | 6.6 s |
| 1250-1499 | 28 | 8.6 s |
| 1750+ | 16 | 11.6 s |

A non-target's after-load tail stays at 6-30 ms at every `cached`. The only
step a target runs there and a non-target skips is the typecheck receipt
(`elif not hir_stream_interface_only`). The parse phase was not split per
unit in the late units (h12 HIR starts at elapsed 242 s), so its share there
is not measured.

**Goal status: not met by this fix alone.** The typecheck tail is 225-313 s
of a ~900-1,084 s late-unit HIR phase. With it removed, a late unit is still
about 700-800 s of HIR, dominated by interface loads, so the row will very
likely still time out.

## Root cause

`driver_streaming_typecheck_receipt_scoped_v1(ctx, name, module,
phase_hir_modules)` -> `collect_module_fn_value_receipt_v1` builds a fresh
`HmInferContext` and calls `register_project_type_methods(phase_hir_modules)`.
That re-registers the type methods, fields and enum variants of **every**
module loaded so far, for **every** typechecked module. In a unit this is
64 targets x up to ~1,850 loaded interface modules, about 6 ms per loaded
module per target. That is O(targets x closure): the unit cost rises with the
closure even though each target is the same size. The whole-program streaming
path has the same shape over all modules.

## Fix (pure Simple)

- `src/compiler/30.types/type_infer/project_type_index_v1.spl`:
  `HmProjectTypeIndexV1` keeps one context equal to the full registration of
  the project dict it was last synced to. It registers only the modules
  appended since the last sync. Exactness:
  - Dict iterates in insertion order and the loop only appends. The
    registered names must be a prefix of `P.keys()`, otherwise it rebuilds.
    The driver calls `invalidate_v1()` when it overwrites an existing key.
  - Pass 2 reads the project trait map only through set inserts. A trait key
    that arrives after its impl was registered is applied to the impl's
    recorded row (`HmPendingTraitImplV1`). A key whose method names change
    forces a rebuild.
- `HmInferContext.project_layer` (`HmProjectTypeLayerV1`): the six
  registration tables are read local-first, then from the layer. They are only
  ever looked up by key, never iterated or removed, so this equals "project
  registered first, local writes after". Nothing is copied per receipt.
- `collect_module_fn_value_receipt_v1` / `collect_module_typecheck_receipt_v1`
  take an optional layer. With no layer they keep the old full registration,
  so every other caller is unchanged.
- `lower_and_check_streaming_surfaces_impl` syncs the index outside the
  receipt's transient scope, only at scope state 0, and passes the layer.
  `SIMPLE_HIR_PROJECT_TYPE_INDEX=0` restores the per-receipt registration.

Spec (red first: missing module, then the pending-trait case red under a
mutant that skips the deferred rows):
`test/01_unit/compiler/types/project_type_index_incremental_spec.spl`, 5/5.
It pins `registrations == 3` for 3 modules over 6 growing syncs (the old shape
is 12), and that the layer equals a fresh full registration after every sync,
for a trait that arrives after its impl, and after a replaced or removed
module. It also checks that layered and full receipts match.

Probe: `test/01_unit/compiler/types/project_type_index_probe.spl` replays
real boot-s6 HIR cache entries (100 decoded, replayed to N interface rows,
every N/T-th row a full-module target, each receipt in a transient scope as in
the driver). Built with the boot-s7 seed lane that builds Stage 2 (seed
`d818d4325575`, `--backend llvm`), MemoryMax=8G:

| rows, targets | before (per-receipt registration) | after (index) | peak RSS before / after |
|---|---|---|---|
| 500, 20 (`both`) | 16.9 s | 2.9 s | 3.80 GB (one run) |
| 1850, 66 | 198.7 s (3.0 s / target) | 8.2 s (0.12 s / target) | 4.15 GB / 3.76 GB |

The 500-row `both` run compared every receipt: 0 mismatches (those receipts
had no errors). Mode `tables` compares the six index tables with a fresh full
registration at every target: 0 mismatches at 10 sync points over 26,030
entries (300 rows). The after path registered 1,847 modules once (1 rebuild);
the before path registered about 66 x 925.

Memory. Registration walks `values()` copies of every class, struct, enum
and impl: about 0.45 MB of scratch per interface module. The runtime never
releases it outside a transient scope; measured as 838 MB for 1,850
registrations with no dict lookup involved. The first index version
(`fe816ae9d42`) kept that scratch: 882 MB retained, and a unit with few
targets peaked about 0.9 GB above the old path. Now
`hm_project_type_delta_scoped_v1` registers each module on an empty context
inside its own scope, promotes only the delta (the new rows of the six tables
plus deferred trait rows), and merges it into the index. That is the driver's
existing begin/pause/promote/end pattern.

After the change, probe `pti_probe_v2` (sha256 `ffcb02f8d3c637f3`, seed
`d818d4325575`, llvm), 100 distinct entries, MemoryMax=8G:

| rows, targets | old ms | new ms | old peak GB | new peak GB |
|---|---|---|---|---|
| 100, 0 | 0 | 0 | 2.88 | 2.88 |
| 100, 1 | 304 | 268 | 2.93 | 2.89 |
| 500, 1 | 1,442 | 1,098 | 3.13 | 2.93 |
| 500, 20 | 15,623 | 2,384 | 3.18 | 2.96 |
| 1850, 0 | 0 | 0 | 2.88 | 2.88 |
| 1850, 1 | 6,377 | 4,255 | 3.86 | 3.09 |
| 1850, 2 | 8,280 | 4,962 | 3.85 | 3.09 |
| 1850, 66 | 207,137 | 9,171 | 4.15 | 3.10 |

RSS kept at the end of the 1850, 1 run: 741 MB on the old path, 216 MB on
the new one. Mode `tables` still shows 0 mismatches, and the spec passes 5/5.
The earlier table above predates this change.

The probe models only the typecheck receipt. In h12 that tail cost 225-313 s
per worker, out of 900-1,084 s of HIR. The probe predicts that tail falls to
about 8 s per unit.

## Answers to the open questions

- **`parses=` per unit: unexplained.** `module_surface_from_tldr_v1` parses each
  summary's stub (`parse_and_build_module`), so stub parses are a candidate.
  One h12 worker shows `summaries=1844 parses=1845`, but other units show
  186->446, 316->563 and 125->446, and the other h12 worker shows
  1834->1796. So `parses` is not simply summaries. Not proven; the next step is
  to count `flat_parse_module_body_calls()` around `module_surface_from_tldr_v1`.
- **Why 486 modules have `no-summary-surface`.** The printed reason is only
  the default. 138 of the 486 carry producer fallback rows: 61
  `unsupported:` (for example `pub(package)`), 54 `conditional:` (`@when` /
  `@else` / `@end`), and 23 `reexport:`. The other 348 have clean summaries on
  disk, so `module_surface_from_tldr_v1` must be returning None for them. The
  candidate rules in `module_surface_tldr_stub_source_v1` (not counted per
  module): a non-extern `fn` with no `->` (its return type comes from the
  body), a cfg attribute on a decl, and a stub parse error. The real
  `fact_reason` is never logged; logging it is the cheap next step.
- **Re-export modules** fall back because the producer emits
  `fallback|reexport:` for `export ... from` / `export use`. Resolving through
  the target's summary is still open.
- **HIR cache hits are reused across units:** every load is a disk hit. But
  each unit loads interface HIR for its whole transitive summary set (about
  1,850 in h12, about 0.28 s each, 520 s per worker). An interface-only load
  still decodes every body and then drops it (`decoded_bodies_dropped=27007`).
  That is the largest remaining term. Next fix: an interface-only decode that
  skips body sections, or a narrower load set.
- **`hir-residency refused reason=file-worker-unit`** is the MIR-shard arm
  refusing inside a file-worker unit. The unit's own arm
  (`[file-worker] hir-residency armed ... keep_full_rows=64`) is active, so
  the refusal is not the cost.

## What remains

- The loop wiring has not run in a real native-build. The driver change
  compiles on the seed llvm lane (a probe importing
  `driver_hir_pipeline_lowering` built 1,068 modules clean), not on Stage 2.
  Each streaming phase now ends with `[hir-project-index] registrations=
  rebuilds= pending_applied= layered= fallback=`. If `rebuilds` is close to
  the target count, or `layered=0`, the fix is a no-op there.
- Verify on a Stage 2 rebuilt from this source (the driver is compiled in:
  `compiler__types__type_infer__inference_control__HmInferContext.register_project_type_methods`
  is a symbol of the boot-s7 Stage 2, `c72dc8e37a7c`).
- The interface-load term above (about 520 s per worker in a late unit).
- `run_fn_value_typecheck_gate_pass` (non-streaming) still registers the
  whole project per module; it can take the same index.
- The `no-summary-surface` coverage gaps listed above.
