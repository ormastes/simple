# Audit: non-`Result` declared return type, body returns `Ok()`/`Err()`

- **Status:** verification_pending — waits for `simple check src/compiler` with a self-hosted compiler that contains `75268f7c578`; eight union-typed functions in `99.loader/module_resolver` still return `Ok`/`Err` (2026-12-23)
- **Found:** 2026-08-08, follow-up to
  `try_operator_early_return_matches_neither_ok_nor_err_2026-08-07.md`
- **Claimed count going in:** 1,385 repo-wide / 888 in `src/` (unverified,
  origin unclear — not reproduced from any doc in this tree)

## Independently-derived count

Built a line-based `awk` classifier against a `git archive origin/main -- src`
extraction (14,133 `.spl` files — matches `git ls-tree -r --name-only
origin/main -- src | grep '\.spl$' | wc -l` exactly, so no symlink
double-counting from `src/compiler/{mir,driver,hir,backend}`). A hit is a
`fn`/`me` whose declared return type does not contain `Result` and whose body
contains `return Ok(...)`/`return Err(...)` or a bare `Ok(...)`/`Err(...)`
tail expression.

**Injection-tested both directions** before trusting any count:
- planted `fn parse_thing(s: text) -> text: ... return Err(...) ... Ok(s)` →
  flagged.
- planted `fn good_result_fn(...) -> Result<text, text>: ... Ok(s)` → not
  flagged.
- both checks re-run after every classifier revision below.

**The naive sweep (any `Ok(`/`Err(` in a non-Result function) found 605 hits
in `src/`.** Manually inspecting samples surfaced three legitimate patterns
the naive sweep conflates with real defects, each confirmed against actual
source and fixed in the classifier, with before/after counts:

1. **Match-arm destructuring of a Result received from elsewhere** —
   `match r: Ok(v): ... Err(e): ...`, `case Ok(v):`, and the `->` arrow form
   `Ok(v) -> v`. Example: `debug_handlers.spl:handle_debug_set_breakpoint`
   pattern-matches a `parse_int` result; it does not construct its own
   Ok/Err. **605 → 184** after excluding colon-arm and `case` forms, **184 →
   ~150** after also excluding string-embedded generator content (below),
   confirmed further down to **31** after adding the `->` arrow form and
   requiring `return Ok(/Err(` or a genuine bare-tail shape.
2. **String literals containing Rust/other-language source text** —
   `src/app/ffi_gen.specs/*.spl` and `src/compiler/90.tools/sffi_gen/specs/*`
   build FFI wrapper specs whose "body" is a *string* of generated Rust code
   containing literal `Ok(...) => ...` / `Err(...) => ...`. 35 hits, all false
   positives — excluded by directory.
3. **Docstring usage examples** — e.g.
   `src/lib/common/validation.spl:require()`'s docstring shows callers how to
   wrap its `Option` result in `Err(...)`; that's prose, not `require`'s own
   return statement. Added `"""..."""` region tracking to stop scanning
   inside docstrings.
4. **A nested `if/elif/else` value assigned to a local `val`** whose *inferred*
   type is `Result`, immediately `match`ed — the function's own declared
   return type is unrelated and correct. Example: `src/app/web_dashboard/
   tmux_api.spl:api_tmux_send` and its duplicate in `llm_dashboard/gui/
   tmux_panel.spl` always `return (i32, text, text)`; the `Err(...)` hit is
   the else-branch of a `val result = if ... else: Err(...)` sub-expression,
   not the function's own tail. Not filterable without real parsing; left as
   a documented residual false-positive risk (manually excluded from the fix
   list rather than blanket-excluded from the count).

**Final count after all four exclusions: 32 candidates in `src/`** (down from
605 naive / claimed 888). Manually verified a further false positive at this
stage too (`parse_runtime_with_mode` in `structural/parse/runtime.spl`, an
arrow-arm case that slipped past an earlier version of the arm-exclusion
regex) — **31 remaining** after that fix.

Classifier and archive kept in scratch, not committed (throwaway audit
tooling, not product code):
`/tmp/claude-1000/-home-ormastes-dev-pub-simple/895f85cb-815f-448b-86ed-4708de028caa/scratchpad/classify.awk`.

## Character of the class

**Not one refactor event — two distinct populations:**

- A **genuine defect subfamily concentrated in `src/compiler/`** (22 of the
  31 remaining hits): `predicate_parser.spl` (6), `arch_rules.spl` (1),
  `dim_constraints.spl`, `blocks/*.spl`, `type_system/effects.spl`,
  `linker_context.spl`, `vulkan_backend.spl`, `95.interp/execution/mod.spl`,
  `99.loader/module_resolver/*.spl` (3, using `T | CompileError` union types
  rather than bare non-Result — a related but distinct shape). This matches
  the "shape (d) refactor damage" story from `b0c98541d2a` /
  `9d4d16b106e2c` (impl-to-free-fn call-shape refactor): functions written
  against a `Result`-returning convention kept a stale non-Result declared
  type through the refactor.
- **Scattered, unrelated organic drift elsewhere** (2 genuine hits found and
  fixed, below, out of `src/lib` + `src/app`): one-off cases where a
  docstring already documented `Result` semantics but the signature was never
  updated to match — no shared origin, no shared commit, no shared author
  pattern found.

So: **mostly a legitimate-pattern-vs-naive-grep problem** (94% of the naive
605 were match-arm/string/docstring/nested-value false positives), with a
**real, much smaller genuine-defect core (~31 in `src/`)** that is itself two
populations — one concentrated refactor-damage family (owned, open, in
`src/compiler/`) and a handful of unrelated drift sites elsewhere.

## Family ownership check (`src/compiler/` sites)

`b0c98541d2a` and `9d4d16b106e2c` fix a *different* symptom of the same
refactor event (folded-receiver method calls / zero-definition call sites),
not this return-type shape directly — but `9d4d16b106e2c`'s own commit
message states the family is still **OPEN (29 remain)**, and
`predicate_parser.spl` / `arch_rules.spl` are explicitly named in this task's
brief as sites already claimed by that lane. Per instruction, **left
untouched** — including `expression_evaluator.spl`, which this checkout
confirms is already gone from `origin/main` `src/` (only present in stale
build/worktree snapshots), consistent with "being deleted by another lane."

## Fix landed (unowned subset)

`src/lib/nogc_sync_mut/src/dl/config_loader.spl` — two sites, no other lane
claims this file, only one internal caller for each (already pattern-matching
`Ok`/`Err`, so the signature fix changes zero call-site behavior):

- `load_config_from_file(path: text) -> DLConfig?` → `-> Result<DLConfig,
  text>`. Docstring already said "Result with DLConfig or error message";
  body is `return Err(...)` / `return Ok(loaded_config)` on every path.
- `extract_dl_config_from_sdn(sdn_value: SdnValue) -> DLConfig?` →
  `-> Result<DLConfig, text>`. Docstring already said "Ok(config) on
  success / Err(message) on invalid format".

Verified: `test/01_unit/lib/gc_async_mut/dl/config_loader_spec.spl` —
`declared>=1 executed=1 passed=1 failed=0 dropped=0`.

## Not fixed here (left for future passes)

The remaining ~29 `src/`-wide genuine hits outside the owned `src/compiler/`
family were not fixed in this pass — this was a triage/audit task, not a mass
rewrite. Re-run the classifier from scratch (fresh injection test first) to
re-derive before trusting the list again; a stale list risks fixing a file
another lane has since deleted or moved, per
`expression_evaluator.spl` above.

---

## Re-verification 2026-08-17 — named file is a FALSE POSITIVE (closed for `src/lib`)

Re-checked by CONTENT (not SHA ancestry), scoped to the file this record's
metadata names, `src/lib/common/validation.spl`.

**`validation.spl` has zero real `Ok(`/`Err(` in executable code.** The only
two hits are at lines 425 and 445, and both sit strictly INSIDE `"""..."""`
docstrings:

- `require()` — docstring spans lines **419-428**; the `return Err(message)`
  is line **425**, inside the `Usage:` example showing a CALLER how to wrap
  `require`'s `text?` return in an `Err`. `require`'s own body is lines
  429-432 (`if condition: nil else: Some(message)`) — no `Ok`/`Err` at all.
- `require_all()` — docstring spans lines **435-446**; `return Err(errors.join("; "))`
  is line **445**, again inside a `Usage:` block. Its body (447+) only pushes
  to an array and returns it.

This is exactly **exclusion category 3 ("Docstring usage examples") of this
record's own audit above, which already names `validation.spl:require()` by
name as a false positive.** The record's `file:` metadata therefore
contradicts its own body — the metadata was the triage error, not the source.
No fix is possible or warranted in this file; nothing to change.

**The "partial fix" is confirmed present in current source**, so that half of
the record is stale too:

```
src/lib/nogc_sync_mut/src/dl/config_loader.spl:22:fn load_config_from_file(path: text) -> Result<DLConfig, text>:
src/lib/nogc_sync_mut/src/dl/config_loader.spl:313:fn extract_dl_config_from_sdn(sdn_value: SdnValue) -> Result<DLConfig, text>:
```

Both signatures now declare `Result<DLConfig, text>` as the audit prescribed.

### Status

**CLOSED for the named file and for `src/lib`.** The genuine remainder is the
~29 `src/compiler/**` sites (`predicate_parser.spl`, `arch_rules.spl`,
`dim_constraints.spl`, `blocks/*.spl`, `type_system/effects.spl`,
`linker_context.spl`, `vulkan_backend.spl`, `95.interp/execution/mod.spl`,
`99.loader/module_resolver/*.spl`) already attributed above to the
`b0c98541d2a` / `9d4d16b106e2c` refactor-damage lane. Those were **not**
touched in this pass: `src/compiler/{10.frontend,20.hir,50.mir,70.backend}/**`
is out of scope for this worker, so that subfamily is **blocked-out-of-scope**,
not unproven-absent. Retitle/rescope this record to the `src/compiler/` family
rather than leaving `validation.spl` as its `file:`.

## Triage 2026-09-13 (BUGFIX-7 lane)

Already fully audited with clear ownership boundaries (22 sites owned by the
src/compiler/ refactor-damage family, 2 unrelated sites already fixed, ~29
remaining genuinely out of scope pending a from-scratch classifier re-run).
Re-deriving the classifier to find new candidates is out of this lane's
per-bug budget. No change made.

---

## Appendix: re-audit 2026-11-05 (`src/lib` + `src/app`, release/1.0.0 base)

Re-ran the audit from scratch on `origin/release/1.0.0` (branch
`work/libbug-w6-resultaudit-20261105`), scope restricted to `src/lib` and
`src/app` per this pass's brief (`src/compiler/**` family remains owned by
the refactor-damage lane and is out of scope here).

### Method

New line-based Python classifier (throwaway, kept in scratch of the
executing session, not committed), same definition as the 2026-08-08 audit:
a `fn`/`me` whose declared return type does not contain `Result` and whose
body contains `return Ok(...)`/`return Err(...)`, a bare `Ok(...)`/`Err(...)`
tail expression, or any other `Ok(`/`Err(` construction. Handles single- and
multi-line signatures, `"""..."""` docstring regions, full-line comments,
and single/double-quoted spans.

Injection-tested both directions before trusting counts, after every
classifier revision:
- planted `fn parse_thing(s: text) -> text:` with `return Err(...)` /
  `Ok(s)` tail → **flagged** (all revisions).
- planted `fn good_result_fn(...) -> Result<text, text>:` → **not flagged**.
- planted match arms (`Ok(v):`), case arms (`case Ok(v): ...`, inline
  `Ok(v): return v`), arrow arms (`Ok(v) -> v`, `Ok(v) => t`), `if val
  Ok(x) = r:` destructuring, docstring-embedded `return Err(...)` → **not
  flagged** (after fixes; the `=>` arm form and inline `case Ok(v): return v`
  form were initially missed and the classifier was corrected, same as the
  2026-08-08 audit's `->` arrow fix).

### Counts

| Stage | Fns flagged |
|-------|-------------|
| Naive sweep (any `Ok(`/`Err(` in a non-Result fn body) | 74 |
| − string-embedded generated Rust (`src/app/ffi_gen.specs/*`, exclusion 2) | 19 |
| − match/case/arrow arms, `if val` destructuring, comments, quoted spans, qualified variants | 43 |
| **Residual candidates** | **12** |

All 74 hits were manually reviewed at source level; every residual
candidate is a false positive. No blanket exclusions were applied to the
residual 12 — each is classified below.

### Residual candidate classification (12 sites, all FALSE POSITIVES)

| Site | Declared type | Verdict |
|------|---------------|---------|
| `src/app/interpreter/helpers/debug.spl:144` `evaluate_watches` | `Array` | Ok/Err constructed as tuple *elements* (`results.push((expr, Ok(v)))`); function returns the Array, never a Result. |
| `src/lib/common/cert/x509_typed.spl:77` `_xt_read_tlv` | `_XtTlv` | Qualified **custom enum** variant constructors `_XtTlv.Err(msg: ...)` / `_XtTlv.Ok(r: ...)`; every return path (and the bare tail) constructs `_XtTlv`, matching the declared type exactly. |
| `src/lib/scv/integrity.spl:27,576,706`; `integrity_checkpoint.spl:9`; `maintenance.spl:96`; `native_shadow.spl:167`; `parser_lock.spl:62`; `shadow.spl:23`; `stabilize.spl:70`; `store.spl:628` (10 fns) | `text` | `scv_content_id_for_file(path) -> Result<text, text>` (store.spl:54) is **compared against** `Ok(chunk)` (`!=` / `==`); `Ok(...)` is a comparison operand, never the function's own return. Each enclosing fn returns `text` (joined error messages / `""`). |

Excluded-population spot checks (beyond the injection tests):
- `src/app/ffi_gen.specs/*` (19 fns): every hit is a line of a string
  literal containing generated Rust `Ok(...) => ...` match arms — exclusion
  2 of the 2026-08-08 audit, confirmed by content.
- `src/app/{model3d,sound,spritesheet}/main.spl`,
  `src/app/spipe_knowledge_provider/*`,
  `src/lib/gc_async_mut/web/browser_session_runtime.spl`,
  `src/lib/scv/{compile_snapshot,snapshot_v2,compile_snapshot_values_v1}.spl`:
  `if val Err(e) = r:` / `if val Ok(x) = r:` — Result destructuring, never
  construction; enclosing returns are `i64`/`bool`/`text` exit codes.
- `src/lib/common/{char_from_code_pure,structural/component/descriptor}.spl`,
  `src/lib/gc_async_mut/slang/.../streaming_readiness.spl`,
  `src/lib/nogc_sync_mut/spec/evidence/counterpart/chrome_dom_snapshot_provider.spl`:
  `Ok(t) => t` / `Err(_) => ""` match arms (the `=>` arrow form).
- `src/lib/nogc_sync_mut/io/tls_common_hooks.spl`,
  `web_ui/command.spl`, `src/lib/nogc_async_mut/async_ring/simple_ring.spl`,
  `src/lib/common/crypto/chacha20_poly1305*.spl`,
  `src/lib/nogc_sync_mut/net/http.spl`: `case <QualifiedType>.Ok(...):`
  arms / tuple patterns mapping a Result to a different outcome type.
- `src/app/portal/controllers/auth_controller.spl`: hits are inside
  `#`-commented-out code blocks.

### Historical fix confirmed present on release/1.0.0

```
src/lib/nogc_sync_mut/src/dl/config_loader.spl:22   -> Result<DLConfig, text>
src/lib/nogc_sync_mut/src/dl/config_loader.spl:313  -> Result<DLConfig, text>
```

`test/01_unit/lib/gc_async_mut/dl/config_loader_spec.spl` (the tracker's
named repro) on this branch: `declared>=1 executed=1 passed=1 failed=0
skipped=0 dropped=0`, run with the phase1 self-hosted binary
(`build/phase_snapshots/phase1_1793422538/simple`, aarch64 Linux host).

### Conclusion

**`src/lib` + `src/app` on `origin/release/1.0.0`: ZERO true
`return-type-result-mismatch` defects remain.** The two genuine drift sites
from the 2026-08-08 pass are fixed and verified; the 12 residual candidates
above are all legitimate Result-as-value / custom-enum-variant /
destructuring patterns. This is consistent with the 2026-08-17
re-verification's "CLOSED for `src/lib`" verdict, now extended to
`src/app` and to the release branch. The genuine open remainder stays the
~22-site `src/compiler/**` refactor-damage family, owned by another lane
and out of scope for this pass.

Limitations recorded: (a) fns with *inferred* return types (no `->`) are out
of this record's declared-type definition and were not swept; (b) the
classifier is line/indent-based, not a real parse — the injection tests and
100% manual review of all 74 naive hits are the correctness backstop, same
as the 2026-08-08 method.

## Verification 2026-11-25 (lane p3-bac) — audit complete for release/1.0.0 scope

Spot-confirmed on `origin/release/1.0.0` (worktree @fcd95d41d60) that the
2026-11-05 appendix's claims hold in-tree:

- `src/lib/nogc_sync_mut/src/dl/config_loader.spl:22` and `:313` both declare
  `-> Result<DLConfig, text>` — the two genuine drift fixes are present.
- The header's "partial fix landed" understated the end state: the 2026-11-05
  from-scratch re-audit of `src/lib` + `src/app` on this branch found ZERO
  remaining true defects (12 residual candidates all verified false
  positives).

The only genuine remainder stays the ~22-site `src/compiler/**`
refactor-damage family owned by the `b0c98541d2a` / `9d4d16b106e2c` lane —
out of scope for this record's `src/lib`/`src/app` metadata. Status: audit
complete for the release branch; no code change made by this lane.

## Fix 2026-11-30 (lane p3-z1, Windows) — `src/compiler/**` remainder fixed

Fresh line-based classifier over all of `src/` on `origin/release/1.0.0`
@`c307391b76f` (injection-tested both directions: planted `-> text` with
`return Err`/`Ok` tail flagged, `-> Result<...>` and `Ok(v):` match arms not
flagged, and a multi-line signature `fn f(\n a: i64\n) -> text:` flagged
after fixing a skip bug that had hidden all multi-line signatures). 65 raw
line hits, every one reviewed at source. **Genuine: 10 functions in 4 files,
all fixed** (declared type changed to the Result the body already builds;
every in-tree caller already did `is_ok()`/`unwrap()`/`match Ok`):

| file | fn | new return type |
|---|---|---|
| `src/compiler/30.types/type_system/effects.spl` | `validate_sync_constraint`, `validate_suspension_context` | `Result<(), text>` |
| `src/compiler/35.semantics/macro_contracts.spl` | `process_macro_contract` | `Result<MacroContractResult, text>` |
| `src/compiler/70.backend/arch_rules.spl` | `parse_arch_rules_block` | `Result<[ArchRule], text>` |
| `src/compiler/70.backend/linker/linker_wrapper_lib_support.spl` | `scan_libraries`, `scan_libraries_with_provider` | `Result<[LibraryInfo], text>` |
| same | `resolve_symbols_from_libraries` | `Result<[ResolvedModule], text>` |
| same | `extract_undefined_symbols` | `Result<[UndefinedSymbol], text>` |
| same | `link_with_libraries` | `Result<text, text>` (tail is `link_to_native`'s `Result<text, text>`) |
| same | `extract_objects_from_resolved` | `Result<[text], text>` |

Earlier-named sites now gone or already correct: `predicate_parser.spl`,
`dim_constraints.spl`, `blocks/*`, `linker_context.spl`, `vulkan_backend.spl`,
`95.interp/execution/mod.spl` produced no hit. `99.loader/module_resolver/*`
use `T | CompileError` unions (a distinct shape, excluded, not changed).

False positives (all reviewed): `val x: Result<..> = if ... else: Err(..)`
sub-expressions (`incremental.spl:710`, `driver_hir_pipeline_lowering.spl`
x3, `driver_pipeline_lowering.spl:755`, `tmux_panel.spl`, `wire_dispatch.spl`,
`ssod_server_v1.spl`), `Result`-typed lambdas inside the fn
(`a2ui_hot_swap_bridge.spl:115`, `host_*_v3.spl`, `host_policy_installation_owner_v1.spl`),
`Ok(rows)` as a constructor argument (`pure_database.spl:3791`), custom enum
`_DerTlv.Err(msg:)` (`rsa_fallback.spl`), and `extern fn` lines that the
classifier joined to the next lines (`upx.spl` x12, `registry_client.spl`,
`compiler_rust/lib/std/**`).

Verification (`C:/dev/keep/seeds/simple-local-20261127l.exe test <spec>
--mode=interpreter`, `SIMPLE_LIB=src`):
- `test/01_unit/compiler/semantics/macro_contracts_spec.spl` 10/10
- `test/01_unit/compiler/linker/linker_wrapper_lib_support_spec.spl` 3/3
- new `test/01_unit/compiler/types/effect_validation_result_spec.spl` 4/4

Not verified: the interpreter does not enforce declared return types, so
these specs pass with or without the signature change — they pin behaviour,
not the type. A typed check (HIR/native compile of these modules) was not
run (no native builds on this host). `arch_rules.spl` has no spec that loads
it (its `Token` / `parse_predicate` deps are local stubs). Status
`fix-implemented-verification-pending`.

Direct re-check of the earlier-named sites (not relying on a classifier miss):
`00.common/predicate_parser.spl` has no `return Ok/Err` or bare tail in a
non-Result fn. `30.types/dim_constraints.spl:585 generate_code -> text` only
holds `return Err(...)` inside generated-code string literals.
`15.blocks/blocks/error_helpers.spl:29` is a docstring example.
`70.backend/backend/vulkan_backend.spl:530 compile_instruction` has a 16-line
signature that ends `-> Result<(), CompileError>`. `95.interp/execution/mod.spl`
is clean, and no `linker_context.spl` exists any more. Classifier limits: it
skips signatures longer than 15 lines and `fn` lines it cannot match to a
`-> T:` return type.

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `wait-verify` — `effect_validation_result_spec.spl` 4/4 PASS, `macro_contracts_spec.spl` 10/10 PASS, `linker_wrapper_lib_support_spec.spl` 3/3 PASS; awaits typed `bin/simple check src/compiler` verification.
