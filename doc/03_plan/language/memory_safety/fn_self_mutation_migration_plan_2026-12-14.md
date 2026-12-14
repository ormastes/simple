# Plain-`fn` self mutation migration plan (2026-12-14)

**Ruling (Fable, 2026-12-14):** a struct `fn` method's receiver is a value copy;
mutators must be `me`. Bug: `doc/08_tracking/bug/fn_self_mutation_migration_2026-12-14.md`
(census, site list). Diagnostic: `W-FN-SELF-STORE` / `W-FN-SELF-MUTATOR`
(`src/compiler/35.semantics/lint/fn_self_mutation.spl`).

## Diagnostic rule

- **STORE** — any `.field` / `[index]` chain rooted at `self`, followed by `=` or a
  compound assignment, inside a plain `fn` method of a `struct`. Mirrors seed
  `is_self_mutation` (E1052), including chains through class-typed fields
  (those write through a shared reference today, but E1052 is syntactic).
- **MUTATOR** — `self.<field...>.m(...)` with `m` in the mutator set
  (push/pop/clear/insert/remove/set/sort/reverse/append/extend/...) when the
  result is discarded: a statement, `_ = ...`, or `val _ = ...`; or an
  element-returning mutator (pop/remove/take/...) bound to a name. Not flagged:
  expression uses that build a new value (`X(f: self.f.push(x))`, `return ...`,
  the tail expression of a fn with a declared return type, the right side of a
  `self.f = ...` store — that line is a STORE).
- Not flagged: `me` / `static fn` methods, classes, types whose kind is not
  known (single-file lint knows only kinds declared in the same file; the repo
  scanner uses a cross-file index and resolves a name declared as both kinds
  by the impl's own directory). Blind spots: one-line `if c: self.x = v` and
  one-line method bodies, stores inside lambdas, local aliases of self fields.

## Ordered steps

| # | step | state | todo |
|---|---|---|---|
| 0 | Warning diagnostic + spec + census | **done** (this branch) | — |
| 1a | 7 compiler sites named by the awk census: `BackendOptions.with_*` x6 -> copy-and-return; `ModuleLoader.begin_bound_execution_v3` / `associate_final_unpin_v3` (+ `moduleloader_*` wrappers) -> `me` | **done** (this branch); seed specs green; **needs Stage 2 verification at the next rebuild** | 1455 |
| 1b | Remaining src/compiler sites found by the diagnostic: `ModuleResolver` (resolution.spl, 32 stores; struct declared in types.spl), `CoreLexer.char_slice` (4 mutator calls on the `slice_parts` scratch buffer) | **source done** (ModuleResolver migrated in b2e211abe4e; the 4 `char_slice` calls reviewed 2026-12-15 as intentional scratch consumed by `join` in the same call and annotated `# lint:allow(fn_self_mutator)`); **Stage 2 verification open** | 1455 |
| 2 | src/lib + src/os: 97 stores (todo 1458), 40 mutator calls (todo 1451); includes `ReflinkTable.bump` / `DedupRefcountTable.bump`, pinned by `test/01_unit/os/services/nvfs/reflink_fn_self_ruling_spec.spl` (active, 10 stores and 3 calls migrated in reflink.spl) | **source done** (scan 2026-12-15: store=0 mutator=0 for src/lib and src/os); native runtime / driver verification open | 1458, 1451 |
| 2b | Legacy `src/compiler_rust/lib/std` (247 stores, 47 mutators, scanned on its own): `interpreter_module/path_resolution.rs:968` still lists it as a fallback — migrate or delete the tree, decide later | open | 1452 |
| 3 | Give E1052 (`check_self_mutation_in_fn_method`) a receiver-kind test and flip the lenient exemption at `memory_check.rs:327` for STRUCT receivers only, for BOTH lanes (native `pipeline/native_project/compiler.rs:830`, run `pipeline/execution.rs:1221`) in ONE PR, once struct `store=0` for every compiled root. Not gated on the class sites | blocked on 1-2 | 1453 |
| 3b | Classes (Fable ruling 2026-12-14): a class `fn` store is visible but breaches the "`fn` is non-mutating" contract — no permanent exemption. Add warn-level `W-FN-SELF-CLASS-STORE` (the scan's `class_store` column: lib 343, os 130, compiler 47, legacy 597), migrate classes to `me` mechanically, then flip E1052 for classes in a later PR | **lint done 2026-12-15** (`W-FN-SELF-CLASS-STORE`, warn-level, stores only; class field mutators write through and are not flagged); class migration and flip open | 1456 |
| 3c | Direct local class fields and a single-call allowance with a reason. See [lint evidence](../../../10_metrics/tracking/fn_self_reference_fields.md). | done | 1457 |
| 4 | Seed redeploy carrying the flip | blocked on 3 | 1454 |

## Verification recipe

```bash
bin/local/simple test test/01_unit/compiler/lint/fn_self_mutation_spec.spl
bin/local/simple run src/app/fn_self_lint/fn_self_scan.spl -- --root=src/lib --root=src/os --root=src/compiler
bin/local/simple run src/app/fn_self_lint/fn_self_scan.spl -- --root=src/compiler_rust/lib/std   # own run: reuses type names
```

Step 3 (struct flip) is admissible when the scan reports `store=0` for every
root that is still compiled (or the legacy tree is deleted); the class flip
(3b) waits for `class_store=0`.

## Progress log

- 2026-12-14 — diagnostic, census (376 struct stores / 91 mutators in 85 files;
  1117 class plain-fn stores), 7
  compiler sites migrated; `BackendOptions` builders found to mutate the
  receiver on the seed lane (spec red -> green).
- 2026-12-14 — The receiver checker reported no remaining struct writes or
  mutator calls in the 26 OS and library files from the original census.
  Pickup delegates the shared transaction update to CallbackTxBox.
  Native verification and a fresh scan of all compiled roots remain open.
  The compiler-library interpreter failed five generic collection examples
  on both 6eecfd91440 and the migration because RangeStepIter.collect was
  unresolved. The direct cursor and list iteration examples passed.
- 2026-12-15 — Fresh census at release/1.0.0 `050a8e85433` (seed
  `bin/local/simple`, 57025416 B, 2026-12-12): `store=0` for src/lib, src/os
  and src/compiler; `mutator=4` (src/compiler, `CoreLexer.char_slice`) ->
  0 after annotating the scratch-buffer calls; `class_store` 343/130/47
  unchanged. Added warn-level `W-FN-SELF-CLASS-STORE` (step 3b, first part):
  `check_fn_self_mutation_source` now checks struct and class blocks in one
  pass, and the scanner counts `class_store` from the new code in that same
  pass (warm scan, same seed: 62.5 s / 3.52 GB two-pass -> 43.1 s / 3.10 GB
  one-pass). The struct-only `check_fn_self_mutation_lines` wrapper lost its
  last caller and was deleted. Spec `fn_self_mutation_spec.spl` 16/19 red ->
  19/19 green. The cross-file scanner counts 520 class stores; single-file
  `bin/simple lint` reports at most that many (it skips an `impl` whose class
  is declared in another file). The new code shares the `fn_self_mutation`
  rule key, so struct and class findings are levelled together. The
  `char_slice` allows are a review disposition, not a migration.
  Step 3 (struct flip) remains gated on the legacy tree (1452) and Stage 2
  verification (1455).
