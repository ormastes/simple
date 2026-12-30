# The "148 stale specs" cluster is NOT stale — the APIs exist, and deleting these specs would have destroyed live coverage

Date: 2026-08-23
Lane: spectriage-1
Status: OPEN (reopened 2026-12-23, vpclean-l1). resolve_flat_methods does not exist; the owner-mutation spec passes again. See `doc/08_tracking/evidence/vpclean_l1_2026-12-23.md`.

Previous status: OPEN — reclassification recorded; no spec deleted, no spec weakened
Engine: Rust seed `bin/release/x86_64-unknown-linux-gnu/simple`, 60650360 bytes, 2026-08-23 04:47

## The claim being refuted

The triage brief handed down to this lane (and the phase-1 sweep clusters
`B-spec-api-drift` 72 rows + `B-spec-source-text-drift` 76 rows = 148) states:

> 148 stale specs ... it tests an API that no longer exists (`lower_module`,
> `TreeSitter`, `ptx_mir_kind_to_primitive` are absent from `src/` entirely;
> these fail against ANY compiler) ... if the feature is genuinely gone, remove
> the spec.

**Two of the three named symbols are not absent, and neither is any other symbol
sampled from the cluster.** Measured with `/usr/bin/grep -rl <sym> src/ | wc -l`
(the wrapped ugrep honours .gitignore, so `/usr/bin/grep` is used deliberately):

| symbol | files in `src/` | brief's claim | verdict |
|---|---|---|---|
| `lower_module` | **65** | absent | FALSE |
| `TreeSitter` | **63** | absent | FALSE |
| `ptx_mir_kind_to_primitive` | 0 | absent | TRUE (2 specs, not 148) |
| `MirLowering` | **54** | — | present |
| `value_of` | **38** | — | present |
| `translate_terminator` | **7** | — | present |
| `header_target` | **1** | — | present |

Had this lane executed its brief as written, it would have deleted on the order
of 148 specs covering APIs that are alive and shipping. That is the destructive
outcome the "PASSING or explicitly not-yet-implemented" policy exists to prevent,
arriving through the one category that authorises deletion.

## What is actually wrong (root cause, one worked case)

`test/01_unit/compiler/backend/cuda_source_global_pointer_abi_spec.spl`
fails with `semantic: variable `MirLowering` not found`. The spec does:

    use compiler.mir.mir.*            # line 10 — glob
    var mir_lowering = MirLowering.new(hir.symbols)   # lines 27, 53, 68

and the type is defined at `src/compiler/50.mir/mir_lowering_types.spl:18`:

    struct MirLowering:

**`mir_lowering_types.spl` carries no `export` line for it at all**, and
`src/compiler/50.mir/mir.spl` names `MirLowering` only inside a comment
(`mir.spl:8`, "Struct definitions (MirLowering, MirError)") — it never re-exports
it. So `use compiler.mir.mir.*` cannot surface the name, and the resolver is
telling the exact truth: no *variable* `MirLowering` is in scope.

This is **an unexported/mis-re-exported symbol reachable only by the wrong import
path** — a module-surface defect — not a deleted feature. The correct dispositions
are "fix the export / fix the spec's import path", never "remove the spec".

Note the failure MESSAGE is what misled the classifier: `variable X not found` and
`method X not found on type nil` read like a vanished API, but are equally produced
by a name that exists and is merely not exported into the path the spec imports.
A classifier keyed on the message text cannot separate the two; only a grep of
`src/` can, and that grep is what the 148-row cluster never had applied to it.

## Measured over the WHOLE cluster (not a sample)

Every backtick-quoted identifier was extracted from the `B-spec-api-drift`
failure messages (54 distinct symbols) and checked for presence in `src/` in a
single combined scan:

    TOTAL=54  PRESENT=48  ABSENT=6      -> 11% genuinely absent, 89% alive

The 6 genuinely absent symbols, in full — these are the ONLY stale-API
candidates the cluster actually contains, and each still needs its own recorded
reason before anything is removed:

    ffi_in_verified_error
    first_unemitted_call_destination
    is_model_complete
    ptx_mir_kind_to_primitive
    resolve_flat_methods
    simpleos_forbidden_allocator_symbols_from_names

So the defensible figure is **~6 stale symbols, not 148 stale specs** — and the
other 48 name live code that the specs simply cannot reach.

## Impact on the cluster

`B-spec-api-drift` (72) and `B-spec-source-text-drift` (76) must be re-triaged
against symbol presence in `src/` before any of them is touched. On the sample
taken here the stale rate is **1 symbol of 7** — and that one accounts for 2 spec
files, not 148. The cluster label "stale" is not supported by evidence for the
overwhelming majority of its members.

`B-spec-source-text-drift` is a further distinct shape not addressed above: those
rows assert on SOURCE TEXT of product files (`expected # Lightweight entrypoint
for `simple native-build`.`). Those fail when the product file is legitimately
edited. They are neither stale APIs nor product defects — they are over-tight
source-text pins, and deleting them is also wrong.

## Twin verdict (cross-implementation rule)

Not applicable in the divergence sense, and stated rather than skipped: this is a
**module-surface/export** defect in Simple source (`src/compiler/50.mir/**`), not
engine behaviour. Both engines resolve `use ... .*` against the same `.spl`
export lines, so an unexported struct is invisible to both; there is no
"passes on one engine" side. Verified the symbol is absent from the seed's own
surface too — the Rust seed does not define a `MirLowering` export that could
mask the gap.

## What this lane did NOT do, deliberately

* Deleted no spec. Removed no assertion. Weakened no matcher.
* Marked nothing `@tag:in-development` on the strength of the "stale" label —
  a live API failing to resolve is a product/module-surface defect (category 1),
  not a not-yet-implemented feature (category 2), and tagging it would have
  converted a real defect into sanctioned debt.

## Follow-up

Re-run the cluster with a symbol-presence pre-filter: for each row, extract the
unresolved name from the message and record `grep -rl <name> src/ | wc -l`.
Rows with count > 0 are export/import defects; only rows with count 0 are
candidates for the stale category, and each still needs its own reason recorded.


---

## Lane disposition 2026-11-13 (p3-misc-b)

reclassification recorded in-file; no spec deleted or weakened per rules. Left as recorded.

## Update 2026-11-29

Re-verified **OPEN** on `origin/release/1.0.0` (Linux aarch64):
- Symbol presence in `src/`: `lower_module` (111 files), `TreeSitter` (65 files), `MirLowering` (138 files). Of the 6 previously-absent symbols, 3 now match in `src/` (`first_unemitted_call_destination`, `ptx_mir_kind_to_primitive`, `sffi_in_verified_error`), while `is_model_complete`, `resolve_flat_methods`, and `simpleos_forbidden_allocator_symbols_from_names` remain 0.
- Worked case `SIMPLE_LIB=src bin/simple test test/01_unit/compiler/backend/cuda_source_global_pointer_abi_spec.spl --mode=interpreter` passes (`4 total, 4 passed, 0 failed`, now importing `compiler.mir.mir_lowering.{MirLowering}`), though `src/compiler/50.mir/mir.spl` / `mir_lowering.spl` / `mir_lowering_types.spl` still do not re-export `MirLowering` directly.
- Full 148-row cluster (`B-spec-api-drift` / `B-spec-source-text-drift`) re-triage remains open.

## Update 2026-11-29 (p3-sweep1j2 — BLOCKED on missing external 148-row artifact & `resolve_flat_methods` implementation)

- **Windows tip verification (`95e491fe797`, `SIMPLE_LIB=C:/dev/lanes/p3-we/src C:/dev/keep/seeds/simple-local-20261127l.exe`):**
  - `test/01_unit/compiler/backend/cuda_source_global_pointer_abi_spec.spl --mode=interpreter`: `4 total, 4 passed, 0 failed` (`outcome=OK`).
  - `test/01_unit/compiler/70.backend/aggregate_return_backend_spec.spl --mode=interpreter` (uses `use compiler.mir.mir.*` alone for `MirLowering`): `1 total, 1 passed, 0 failed` (`outcome=OK`).
  - Direct seed probe (`use compiler.mir.mir.*` -> `MirLowering.new(SymbolTable.new())`): exits 0 (`ok`). Note: `mir_lowering_types.spl` has no `export` list so all structs remain visible by default; adding a partial `export` list would hide sibling types in `mir_lowering_types.spl`.
  - Remaining 3 absent-in-`src/` symbols checked across `src/` and `test/`:
    - `is_model_complete`: 0 matches in `src/` and `test/` (migrated to `is_fully_proven()`).
    - `simpleos_forbidden_allocator_symbols_from_names`: 0 matches in `src/` and `test/`.
    - `resolve_flat_methods`: 0 matches in `src/` (tracked separately in `doc/08_tracking/bug/undeclared_imported_symbols_census.md`); `test/01_unit/compiler/semantics/flat_imported_method_resolution_spec.spl --mode=interpreter` fails `1 total, 0 passed, 1 failed` (`semantic: function \`resolve_flat_methods\` not found`).
- **Blocker:** The 148-row cluster tables (`B-spec-api-drift` / `B-spec-source-text-drift`) from the 2026-08-23 triage brief are not committed anywhere in the repository (`rg` finds zero occurrences outside `simple_hardening_plan_2026-08-21.md` and this doc), so the full 148-row re-triage cannot be re-executed from in-tree artifacts. Kept `open`.

## Update 2026-11-30 — lane p3-z3 (Windows): symbol-derived 30-spec batch, 2 fixed, causes for the rest

The 148-row table is still not in-tree, so this lane built the batch from the symbols this record names. It ran
`git grep -l -e ptx_mir_kind_to_primitive -e first_unemitted_call_destination -e sffi_in_verified_error
-e ffi_in_verified_error -e header_target -e translate_terminator -e "TreeSitter."` over
`test/01_unit test/02_integration test/03_system`, which matched **30 specs**. Each was run once in sequence:
`SIMPLE_LIB=<worktree>/src C:/dev/keep/seeds/simple-local-20261127l.exe test <spec> --mode=interpreter`
(base `c307391b76f`).

**26/30 green at tip with no change.** That confirms the premise refutation: these APIs are alive and reachable.

**Fixed (2):**
- `test/01_unit/compiler/parser/treesitter_visibility_spec.spl` 1/2 -> **2/2**. This was a real product defect.
  `pri` is a contextual identifier, and no lexer emits `TokenKind.KwPri`. `TreeSitter.parse_visibility` only matched
  `KwPri`, so `pri fn local_fn()` was dropped from the outline entirely: a probe showed `only-pri functions=0`. The
  example then indexed `functions[1]` out of bounds. `parse_top_level_item`
  (`src/compiler/10.frontend/treesitter/outline.spl`) now consumes an identifier `pri` as the private modifier, the
  same way the module-item parser does (`enum_module_body.spl:914`). Regression check after the change: the
  treesitter suite is unchanged-green (`treesitter_spec` 11/11, `treesitter_parser_spec` 3/3,
  `treesitter_tree_real_spec` 5/5, `parser_outline_spec` 1/1, `usage/treesitter_parser_spec` 13/13,
  `usage/treesitter_tree_spec` 14/14).
- `test/01_unit/compiler/backend/wasm_mir_to_wat_spec.spl` 47/48 -> **48/48**. This was spec drift. The DecisionProbe
  example built `MirInstKind.DecisionProbe` with 10 payload values (`payload arity mismatch: expected 6, got 10`), but
  the variant (`mir_instruction_kinds.spl:116`), its JSON codec, the portable decoder and the coverage admission all
  carry 6. The constructor now uses the 6-field shape. The assertions on the `unlowered DecisionProbe` WAT text are unchanged.

**Still red, with precise causes (not fixed):**
- `test/01_unit/compiler/driver/bootstrap_mir_to_llvm_owner_mutation_source_spec.spl` 12/21 is the
  `B-spec-source-text-drift` shape. It pins source text that a refactor removed: `translator.select_bootstrap_module(`
  and `me select_bootstrap_module` now occur nowhere in `src/`, and `driver_bootstrap.spl` has none of the three pinned
  call strings. Re-pinning requires the owner of the bootstrap MIR->LLVM path to say what the invariant now is.
- `test/03_system/feature/usage/treesitter_error_recovery_spec.spl` 13/15: the two doc-comment examples. A probe shows:
  - `## doc` lines never reach the outline: `doc_comment` is empty for both functions and structs.
  - `FunctionOutline.has_doc_comment` (built as `doc.?` in `outline_decls.spl:216`) reads back as an error/nil value
    under the interpreter rather than `false`.

  The doc-comment capture path in `TreeSitter.advance` (which accumulates `Ident` tokens starting with `##`)
  apparently never sees those tokens from the core lexer. Not fixed in this lane.
- `test/01_unit/compiler/semantics/flat_imported_method_resolution_spec.spl` 0/1: `resolve_flat_methods` does not
  exist in `src/`. As a probe only (reverted, not committed), a thin wrapper over `MethodResolver.resolve_function` got
  past the missing-name error. The example then failed `expected 4 to equal 0` on one of its two error-count assertions (lowering errors or resolver errors; which one was not determined), and every
  owner resolution came back empty. The spec asserts a flat entry-closure owner-resolution feature that is not delivered.
  Owner decision: implement it or retire the spec.

Status: **open**. The full 148-row re-triage still needs the original table.

Scope note on the `pri` fix: it covers top-level items only. Member-level `pri` is **not** covered. A probe of
`class X:\n    pri fn m():\n        0\n    pub fn n():\n        1` on the fixed tree gives `methods=0 fields=1`:
the member parser (`outline_decls.spl:405`/`:488`, via `parse_visibility`, whose `KwPri` branch no lexer reaches)
reads `pri` as a field name and loses both methods. Fixing it needs one token of lookahead to separate `pri fn`
from a field named `pri`, which the real parser gets from `parser_class_member_followed_by_colon`. Left open.

**Update 2026-11-30 (p3-v3): member-level `pri` fixed.** `TreeSitter.peek_next_kind` (`outline_lexer.spl`) scans
one token ahead on a copy of the value-struct lexer; `parse_visibility` (`outline_decls.spl`) now consumes an
identifier `pri` as `Visibility.Private` unless the next token is `:`. Every member parser (class, actor, struct,
trait, impl) goes through `parse_visibility`, and the top-level special case in `outline.spl` now just delegates.
`treesitter_visibility_spec.spl` gained two examples (`pri fn`/`pri me` in a class body give 3 methods and 0
fields; a field named `pri` stays a field): 3/4 with the fix stashed, 4/4 with it
(`C:/dev/keep/seeds/simple-local-20261127l.exe test test/01_unit/compiler/parser/treesitter_visibility_spec.spl`).
The cluster as a whole stays open.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Verified on ARM64 Linux (`--mode=interpreter`): `treesitter_visibility_spec.spl` `4/4 PASS`, `wasm_mir_to_wat_spec.spl` `48/48 PASS`, `aggregate_return_backend_spec.spl` `1/1 PASS`; `bootstrap_mir_to_llvm_owner_mutation_source_spec.spl` `12/21` (9 fail, source-text drift); `cuda_source_global_pointer_abi_spec.spl` and `flat_imported_method_resolution_spec.spl` timed out at 50s (`rc=124`). Cluster remains `open` (148-row table absent, named residuals unresolved).

## 2026-12-16 — release/1.0.0 Residuals & Prevention (Lane G)

Verified on Windows Stage-4 `simple.exe` (`Simple v1.0.0-rc.1`, SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`) against `origin/release/1.0.0` (`3353ff64b3f4`, including `9ac303ece34c`), implementation commit `2598d5ca2662ff414a15f4ebbc54ae04e5277f62` (9 files):

**Fixed & Verified (`--interpret`):**
- `test/01_unit/compiler/driver/bootstrap_mir_to_llvm_owner_mutation_source_spec.spl`: repaired `MirTerminator.CallTerminator` 7-slot shape (`unwind_payload_dest`, `unwind_type_tag_dest`), replaced `extern fn rt_file_read_text` with `std.io_runtime.{file_read}`, and fixed `MirBlock.bootstrap_ret_*` (`src/compiler/50.mir/mir_instruction_graph.spl`) to use `value.?` / `not value.?` for `MirTerminator.Ret(nil)`. Result: **21/21 ok (0 failed)**; RED/GREEN mutation on `bootstrap_ret_kind` confirmed `20/21` (`Expected 0, got 3`) -> restored **21/21 ok**.
- `TreeSitter` doc-comment recovery (`src/compiler/10.frontend/treesitter/outline_lexer.spl`, `outline.spl`, `outline_types.spl`, `outline_decls.spl`, `outline_members.spl`): added `collect_core_doc_comments_between` and `treesitter_collect_core_doc_comments` to recover `##` lines skipped by `CoreLexer`, `outline_doc_present` for `has_doc_comment`, and `skip_block()` doc-comment clearing. Added unit spec `test/01_unit/compiler/parser/treesitter_doc_comment_capture_spec.spl`: **2/2 ok (0 failed)**; RED/GREEN mutation confirmed `0/2` -> restored **2/2 ok**.
- Prevention spec `test/01_unit/compiler/stale_cluster_symbol_presence_prevention_spec.spl`: verifies live symbol-presence and surface-drift classification over `src/` (`lower_module`, `TreeSitter`, `parse_outline`, `MirLowering`, `MirToLlvm`, `MirToWat`, `CudaBackend`, `ptx_mir_kind_to_primitive`, `resolve_methods` vs absent `resolve_flat_methods`). Result: **5/5 ok (0 failed)**; RED/GREEN mutation confirmed `4/5` -> restored **5/5 ok**.

**Honest Remaining Blockers (cluster kept `open`):**
- Original 148-row `B-spec-api-drift` / `B-spec-source-text-drift` artifact remains absent from the repository.
- `test/01_unit/compiler/parser/treesitter_visibility_spec.spl` and `test/03_system/feature/usage/treesitter_error_recovery_spec.spl`: left untouched at `origin/release/1.0.0` (preserving `# @tag:in-development` neutralization; `only-compiled` is a dead tag per `scripts/check/check-bdd-tagged-block-drop.shs`). Prebuilt Stage-4 `--interpret` fails on `CoreLexer.char_slice` self-writeback (`struct field assignment through self is not written back to the caller`).
- `test/01_unit/compiler/semantics/flat_imported_method_resolution_spec.spl`: fails in HIR lowering (`unresolved name: resolve_flat_methods` — 0 occurrences in `src/`; `HirExprKind.MethodCall` arity mismatch 5 vs 4; `unresolved type: Module`). Left untouched as unimplemented feature.
- Remaining cluster specs failing at runtime under prebuilt Stage-4 `v1.0.0-rc.1` `--interpret`:
  - `test/01_unit/compiler/70.backend/aggregate_return_backend_spec.spl`: `unresolved method call: empty (receiver kind function)` at `src/compiler/20.hir/hir_lowering/types.spl:847:33`.
  - `test/01_unit/compiler/backend/wasm_mir_to_wat_spec.spl`: `unresolved method call: translate_instruction (receiver kind object)` at line 83:5.
  - `test/01_unit/compiler/backend/cuda_source_global_pointer_abi_spec.spl`: `597/597` parse+HIR PASS, runtime error `invalid operands for >=`.

## 2026-12-20 — Windows host STATIC reassessment (lane ls-c, work/ls-c-20261220)

`.spl` execution is not possible on this host lane, so the reassessment is
purely static: file existence, `@cover` owner-path existence, `use`-import
module/symbol resolution against `src/`, literal `src/` path references, and
known-absent symbol probes. Caps: 40 specs reassessed, census repairs ≤ 10.

**Batch.** The 148-row table is still absent, so the 2026-11-30 recipe was
re-run: `git grep -l` for the cluster symbols (`ptx_mir_kind_to_primitive`,
`first_unemitted_call_destination`, `sffi_in_verified_error`,
`ffi_in_verified_error`, `header_target`, `translate_terminator`, `TreeSitter.`)
over `test/{01_unit,02_integration,03_system}` now matches **51** specs (was 30
— the tree grew). 40 reassessed = the 9 census-named specs + 37 of the 51;
14 lowest-signal batch matches dropped to stay under cap: `app/lsp/wasm_*` (2),
`99.loader/*` (2), `blocks/*` (2), `parser/cli_spec.spl`,
`verification/verification_diagnostics_spec.spl`, `transition/*` (2),
`treesitter/treesitter_session_catalog_spec.spl`,
`driver/native_build_cache_plumbing_spec.spl`,
`backend/mir_to_llvm_no_exceptions_spec.spl`,
`03_system/tools/llm/claude_full/utils/bash/ParsedCommand_spec.spl`.

**Results (40/40):**

- **File existence: 40/40 present.**
- **Owner tags: 40/40 clean.** Every `# @cover` path in all 40 specs exists on
  disk, and every `use a.b.{...}` / `use a.b.*` import resolves to a real
  module file whose text declares the imported names (one-pass Python static
  scan over the 40 files; method: `@cover` existence + `use` resolution +
  known-absent-symbol grep). Every literal
  `src/**.spl` path string in the prevention spec exists. **0 spec-header
  repairs were needed** — no owner tag was provably wrong.
- **38/40 fully clean** statically (no known-absent symbol references).
- **2 stale-suspects, both already recorded, neither a new defect:**
  - `test/01_unit/compiler/semantics/flat_imported_method_resolution_spec.spl`
    still references `resolve_flat_methods` (0 occurrences in `src/`, re-verified
    by grep 2026-12-20). Spec asserts a flat entry-closure owner-resolution
    feature that is not delivered. **NEEDS-OWNER** (implement or retire);
    NEEDS-RUNTIME to confirm current failure mode.
  - `test/01_unit/compiler/stale_cluster_symbol_presence_prevention_spec.spl`
    references `resolve_flat_methods` only as a deliberate *absent-symbol*
    classification probe (lines 79-88 assert `absent_from_src`) — verified
    in-file; **not** staleness. Spec is statically sound.

**New finding (false green):** `test/01_unit/compiler/parser/treesitter_visibility_spec.spl`
is a single `describe "TreeSitter Scoped Visibility Parsing", tag: ["only-compiled"]:`
(lines 17-65) containing ALL FOUR examples. Per
`scripts/check/check-bdd-tagged-block-drop.shs` the `tag:` named argument
occupies the block's hard-coded positional index, so the **entire body vanishes**
and the verdict line still reports `dropped=0` — the 4/4 receipts of
2026-12-08 and 2026-12-18 are therefore **vacuous** (declared-but-never-run).
**NEEDS-OWNER**: drop the dead `only-compiled` kwarg (or wire a compiled-mode
lane); until then this spec contributes no live coverage.

**Census repair #1 (annotation, ≤10 cap):** the 2026-12-16 Lane G entry above
states treesitter_visibility_spec was left "preserving `# @tag:in-development`
neutralization". That is provably wrong for this file: `# @tag:in-development`
appears nowhere in it — not at HEAD nor at `3353ff64b3f4` (both checked by
grep) — and the file was genuinely unmodified by that lane. Its only
neutralization is the dead `only-compiled` kwarg described above, which is a
false green, not an honest SKIP. (`# @tag:in-development` *is* present and
honest-SKIP on the six `test/03_system/feature/usage/treesitter_*` specs —
that part of the 2026-12-16 record stands.)

**Dispositions:** 38 OK-static; 1 NEEDS-OWNER + NEEDS-RUNTIME
(`flat_imported_method_resolution_spec`); 1 NEEDS-OWNER false green
(`treesitter_visibility_spec`); 6 usage specs NEEDS-RUNTIME under their honest
`@tag:in-development` SKIP. Runtime re-runs of `aggregate_return_backend`,
`wasm_mir_to_wat`, `cuda_source_global_pointer_abi`,
`bootstrap_mir_to_llvm_owner_mutation_source` remain NEEDS-RUNTIME on a
deployed self-hosted binary. Cluster stays **open**.
