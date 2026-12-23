# SFFI authority census omits ambient raw calls
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** wait-verify (2026-12-23: the census tool gives one contract id to all five inventories, 5/5; still needed: the three call-row specs on a native binary, a whole-tree census, and use of the id by the runtimes)
**Observed:** 2026-08-24

## Evidence

`src/compiler/70.backend/backend/common/mir_text_codegen.spl` directly calls
`rt_env_get("SIMPLE_ALLOW_UNLOWERED_MIR")`, but has neither a local extern
declaration nor an explicit import from a path containing `sffi`. The current
`scripts/audit/sffi-call-authority-census.shs` intentionally builds its raw-name
set only from those two source patterns, so its full call-site output contains
no row for this executable boundary.

The measured headline total of 21,267 raw calls is therefore a lower bound, not
an authoritative inventory. Adding a duplicate extern declaration merely to
satisfy the scanner would violate canonical ownership and hide the defect.

## Required fix

Generate the authoritative inventory from resolved HIR symbol identity after
imports, aliases, re-exports, aspects, and generated declarations are applied.
Each call row must identify its declaration/provider owner and distinguish a
foreign symbol from a pure-Simple function that happens to use an `rt_*` name.
The source scanner may remain a fast migration smoke test, but its report and
ratchet must label coverage as partial until reconciled against the HIR output.

## Partial source-level improvement

Wildcard imports from an SFFI path are now recognized. Within those files the
scanner adds direct `rt_*`/`spl_*` candidates to its per-file compiled raw-
symbol regex. A fixture proves a wildcard-imported raw call is classified while
the same spelling inside text remains ignored.

This discovers 155 additional rows, including the LLVM-library fallback call.
The truly ambient `common/mir_text_codegen.spl` call still lacks a declaration
or SFFI import and remains invisible, so this issue stays open pending resolved
HIR identity.

## Acceptance

1. The ambient `mir_text_codegen.spl` call appears exactly once.
2. A local pure-Simple `rt_*` function is not classified as foreign.
3. Aliased and re-exported extern calls retain their canonical provider owner.
4. Interpreter, JIT, native, dynload, and SimpleOS inventories consume the same
   resolved contract ID.
5. The generator remains linear in resolved calls plus declarations and adds no
   per-call runtime lookup or allocation.



---

## Lane disposition 2026-11-13 (p3-misc-b)

open census gap; owner: SFFI authority lane.
---

## Addendum 2026-11-13 (live-p3-l4, work/live-p3-l4-20261113, base f790f7f266e) — named defect eliminated; architectural gap remains

The ambient call this record names is GONE at this base: `src/compiler/70.backend/backend/common/mir_text_codegen.spl` contains no `rt_*` call — the `SIMPLE_ALLOW_UNLOWERED_MIR` escape hatch now routes through `std.nogc_async_mut.sosix.environment.sosix_env_get_nullable` (:15,:305), i.e. the `std.nogc_sync_mut.io_runtime.env_get_nullable` facade, with raw ownership in the sffi env modules. Ran `scripts/audit/sffi-call-authority-census.shs` over the whole tree: `mir_text_codegen.spl` produces NO census row (verified by grep over the 20,704-line report) — acceptance criterion 1 is satisfied vacuously because there is no ambient call left to classify, and no duplicate extern was added to game the scanner (the rejected path stayed rejected).

What remains open is the architectural half of "Required fix": the authoritative inventory from resolved HIR symbol identity (criteria 2-5), owned by the SFFI authority lane. The census still reports 15,339 `missing` rows repo-wide (many inside the canonical `_sffi.spl` owner files themselves, e.g. `src/app/io/compress_sffi.spl`), which is precisely the partial-coverage labeling this record says the scanner must carry. No in-lane change beyond this verification. Owner: SFFI authority lane.

---

## Slice 2026-12-05 (sffi-ambient) — PARTIAL (specs pass on seed; native & whole-tree open)

`src/compiler/90.tools/sffi_audit/hir_inventory.spl` was aggregate-only. It now
also emits one `SffiHirCallRow` per resolved raw call (`sffi_hir_call_rows`):
file/span, displayed name (preserving aliased bindings via `HirModule.symbols`
scopes), canonical declared name, provider owner (`declaration_owner_v1`, else
`defining_module`, else empty = unknown; never the caller), and kind
(`foreign|aliased|indirect`). Only symbols resolved as extern/raw-callable
produce rows, so a local pure-Simple `rt_*` function is never foreign
(criterion 2) and an alias keeps its canonical provider (criterion 3). Cost is
linear in resolved calls plus declarations, no per-call lookup beyond the
precomputed dicts (criterion 5). Specs executed directly via `bin/simple` with
`SIMPLE_LIB=$PWD/src`:
- `test/01_unit/compiler/tools/sffi_hir_call_rows_spec.spl`: 4 examples, 0 failures
- `test/02_integration/compiler/sffi_hir_call_rows_spec.spl`: 1 example, 0 failures
- `test/03_system/compiler/sffi_ambient_census_acceptance_spec.spl`: 2 examples, 0 failures

Remaining: running the 3 specs on a native binary, driving `sffi_hir_call_rows`
over the whole tree, and having interpreter/JIT/native/dynload/SimpleOS
inventories consume the same contract ID (criterion 4); see todo row 895. The
shell census stays labelled partial.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- `sh scripts/audit/sffi-call-authority-census.shs --selftest`: PASS (`14792 missing`, `4159 lexical_unsafe`, `2121 ambient`, `1905 function_unsafe`).
- `test/02_integration/compiler/sffi_hir_call_rows_spec.spl`: 1/1 PASS (`--mode=interpreter`).
- `test/03_system/compiler/sffi_ambient_census_acceptance_spec.spl`: 2/2 PASS (`--mode=interpreter`).
- `test/01_unit/compiler/tools/sffi_hir_call_rows_spec.spl`: timed out (>50s) in Rust seed interpreter.
- Pending: native binary run of all 3 specs, whole-tree `sffi_hir_call_rows` run, and cross-runtime contract ID consumption (criterion 4).

## 2026-12-09 Verification (w7-5 bugs-3, branch `work/goal-w7-p2-sffi-895-910-911-20261209`)

- **Status:** `wait-verify`
- `test/01_unit/compiler/tools/sffi_hir_call_rows_spec.spl`: 6/6 PASS (`--mode=interpreter`, `SIMPLE_LIB=$PWD/src`, completed in ~106s).
- `test/02_integration/compiler/sffi_hir_call_rows_spec.spl`: 1/1 PASS (`--mode=interpreter`).
- `test/03_system/compiler/sffi_ambient_census_acceptance_spec.spl`: 2/2 PASS (`--mode=interpreter`).
- `sh scripts/audit/sffi-call-authority-census.shs --summary`: PASS (`22992 raw_call_sites`, `4251 distinct_called_symbols`, `14772 missing`, `4183 lexical_unsafe`, `2121 ambient`, `1916 function_unsafe`).
- Remaining (unchanged): native binary run of all 3 specs, whole-tree `sffi_hir_call_rows` execution, and cross-runtime contract ID consumption (criterion 4).


## 2026-12-17 carbon-bugclose-L3 (`verification_pending`, `linux_aarch64`)

- Verified on `thor` (`linux_aarch64`, base `dd6ad615d4f`):
  - `test/01_unit/compiler/tools/sffi_hir_call_rows_spec.spl`: 6/6 PASS (`SEED` `--mode=interpreter`, `SIMPLE_LIB=src`).
  - `test/02_integration/compiler/sffi_hir_call_rows_spec.spl`: 1/1 PASS (`SEED` `--mode=interpreter`, `SIMPLE_LIB=src`).
  - `test/03_system/compiler/sffi_ambient_census_acceptance_spec.spl`: 2/2 PASS (`SEED` `--mode=interpreter`, `SIMPLE_LIB=src`).
  - `sh scripts/audit/sffi-call-authority-census.shs --summary`: PASS (`25277 raw_call_sites`, `4619 distinct_called_symbols`, `3543 caller_files`, `5610 lexical_unsafe`, `2334 function_unsafe`, `15571 missing`, `1762 ambient`).
- Remaining (verified absent in `src/compiler/90.tools/sffi_audit/`): native binary execution of the 3 specs, whole-tree `sffi_hir_call_rows` execution, and cross-runtime contract ID consumption across interpreter/JIT/native/dynload/SimpleOS (criterion 4). Status stays `verification_pending`.

## Verification Update (2026-12-22, Wave P2, `linux_aarch64`, `F_BASE=5f1e910f36e351bc89c58959a4b08dbde7eb362b`)

- **Disposition:** HELD `verification_pending`.
- Frozen seed (`sha256: b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`, `--mode=interpreter`, `SIMPLE_LIB=src`):
  - `test/01_unit/compiler/tools/sffi_hir_call_rows_spec.spl`: `6/6 PASS` (`rc=0`).
  - `test/02_integration/compiler/sffi_hir_call_rows_spec.spl`: `1/1 PASS` (`rc=0`).
  - `test/03_system/compiler/sffi_ambient_census_acceptance_spec.spl`: `2/2 PASS` (`rc=0`).
- `sh scripts/audit/sffi-call-authority-census.shs --summary` (script `sha256: 15c1a5984daad4346cc83660d2e6a4d0908fc89bda8a08820002c109e92b1b58`): `PASS` (`rc=0`, `raw_call_sites=25507`, `distinct_called_symbols=4647`, `caller_files=3565`, `lexical_unsafe=5701`, `function_unsafe=2392`, `missing=15583`, `ambient=1831`, `coverage: partial: source scanner; ambient rows lack resolved HIR owner`).
- **Remaining blocker:** native binary execution of the 3 specs, whole-tree `sffi_hir_call_rows` execution, and cross-runtime contract ID consumption (criterion 4) (`crit_p2_b3_native_hir_and_contract_id`, `not_run`).
- Evidence: `doc/08_tracking/evidence/wave_p2_vp_bug_drain_2026-12-22.md`.
