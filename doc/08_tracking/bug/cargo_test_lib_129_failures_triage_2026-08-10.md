# `cargo test -p simple-compiler --lib` — 135-failure triage (2026-08-10)

Status: CLOSED (2026-12-13; 0 src/compiler_rust-local persistent failures on Linux ARM64; 129-failure premise obsolete) — original triage + 2026-11-11 lane p3-seedA + 2026-12-13 W2 closure. In a FULL worktree at the lane base (`origin/release/1.0.0` `79d5af6723f6`) the `--lib` target compiles
and is overwhelmingly green: the flagged `import_loader` "aliased trait folder" failure is gone
(18/18), and a focused re-measure of the remaining genuine failures finds only
`module_resolver::test_single_file_mode` (a Windows path-portability *fixture* bug, FIXED this
lane — now 58/58), `cache_host::opens_a_real_root…` (Windows runtime-extern behavior), and
`mir::…::primitive_field_method_call_is_builtin_qualified` (a mir-lowering expectation) — the
latter two left to their owners. Header flipped from "OPEN (P2)".
**Predecessor:** `cargo_test_lib_e0063_missing_struct_owner_fields_2026-08-09.md`

The E0063 fix (`0a99948d436`, confirmed ancestor of `origin/main`) made this
target compile for the first time. Baseline run: **3,557 passed / 135 failed**.
After the fix in this document: **3,563 passed / 129 failed**, with a
before/after set-diff showing 6 fixed and **0 new**.

## Category A — cascade artifacts, NOT defects (25 of 135)

29 failures reported `PoisonError`. `native_project/tests.rs` and the GPU
device-mem-counter tests share `static LOCK: OnceLock<Mutex<()>>` guards
(tests.rs:227/232/636). A test that panics while holding one poisons it, and
every later `.lock().unwrap()` fails with `PoisonError` — masking each test's
real message.

Re-ran all 29 in isolation: **25 pass** (22 of 26 `native_project`, all 3
`device_mem_counter_tests`). Only 4 are genuine (folded into Category D).

**Confidence: high** (direct isolated-run evidence both ways).
**Action:** these guards should use `lock().unwrap_or_else(|e| e.into_inner())`
so one panic stops laundering 25 unrelated results.

### RESOLVED 2026-08-10 — poison recovery applied, 24 results un-masked

Applied `lock().unwrap_or_else(|e| e.into_inner())` to every test-serialization
`Mutex<()>` guard (these serialize env-var mutation between tests; they guard no
shared data, so recovering the inner guard after a panic is sound):

- `pipeline/native_project/tests.rs` — all `*_lock().lock().unwrap()` call sites
  for the three guards at lines 227 (`simd_tier_env_lock`), 232
  (`process_dir_lock`), 636 (`no_stub_fallback_env_lock`), plus every
  `runtime_bundle_env_lock()` site (35 lines total).
- `pipeline/execution.rs` — 10 `runtime_bundle_env_lock()` test sites (the guard
  itself is defined here as `runtime_bundle_env_lock_for_tests`, line 138).
- `interpreter_extern/gpu.rs` — 4 `TEST_LOCK` sites in `device_mem_counter_tests`.

`VK_STATE` and `DEVICE_ALLOCS` were deliberately left alone — those protect real
shared state, where poisoning is meaningful.

**Measured on this commit's parent vs. this commit** (`cargo test -p
simple-compiler --lib`, full suite both sides; the baseline had already drifted
from 129 to 78 failures because of sibling fixes landing the same day):

| | before | after |
|---|---|---|
| passed | 3,616 | 3,640 |
| failed | 78 | **54** |
| `PoisonError` occurrences | 26 | **0** |

Set-diff: **24 fixed, 0 new**. All 24 were masked results that pass once
un-masked — 22 `native_project::tests::*` (the `runtime_bundle_*` /
`stage4_*` family) and 2 `device_mem_counter_tests`
(`free_of_untracked_ptr_is_a_safe_noop`,
`live_and_peak_externs_read_the_same_atomics`). None of the un-masked tests
turned out to be a genuine failure.

The remaining genuine failures in these modules are **still visible and now
report their real messages** rather than `PoisonError` — e.g.
`device_mem_counter_tests::alloc_bumps_live_and_peak_bytes` and
`::peak_survives_free_seeded_leak` now show `assertion left == right failed` at
`gpu.rs:108`, and 15 `native_project::tests::*` (core-c lane / stage4 / import-map)
continue to fail on their own assertions. This change altered only how results
are reported; it hid nothing.

## Category B — assertion on a production branch that no longer exists (51)

50 `mir::lower::tests::branch_coverage::gpu_errors` + 1 `…::memory`, all
`assertion failed: result.is_err()`, all built on one helper:

    // helpers.rs:75 — "make an expression that causes lower_expr to return Err"
    HirExprKind::Global("Bogus::Nope")

`lower_global_expr` (`mir/lower/lowering_expr_ident.rs:45`) was **deliberately
widened** to `if variant_exists || expr_ty == ANY || name.contains("::")` with
an in-code comment saying it emits `EnumUnit` by name "rather than failing the
build". So the helper cannot fail any more.

I probed 6 candidate replacement expressions (`Deref`, `FieldAccess` on i64,
`Await`, `Index`, `StructInit` with a bogus `TypeId`, and the current helper):
**every one lowered OK**. `lower_expr` is now fail-open for all leaf shapes, so
the GPU-intrinsic argument-error branches these 51 tests target are
**unreachable dead code**.

**Confidence: high** (root cause read in production source + empirical probe).
**Not a mechanical fix** — it needs a decision: restore an error path, or delete
51 tests plus the dead branches. Deliberately left RED per the testing rule.
All 51 consumers of `failing_expr()` currently fail, so there is no passing
consumer to protect when this is addressed.

### RESOLVED 2026-08-10 — it was a LATENT COMPILER DEFECT, now fixed

**Verdict: the fail-open is wrong, not the tests.** Archaeology + an end-to-end
probe settle it.

*Archaeology.* `name.contains("::")` entered on 2026-02-27 (`6da00decc78`, "fix:
improve parser for native-build success (62→52 failures)") as the **error gate** —
`if name.contains("::") { return Err("unknown enum variant") }`, commented
"genuine error". Some later commit inverted it into the **success** condition
(`variant_exists || ANY || contains("::")`). Every commit that touched the
predicate since is a `chore:`/`wip:` bulk sync or a tree-wipe/restructure, so the
inversion has no reviewed rationale anywhere in history — only the in-code
"rather than failing the build" comment, written to unblock a *different* defect
(cross-module type-registry losing an enum's metadata for `Effect::Compute`).

*Downstream severity: dangerous, not harmless.* Real program, seed compiler:

    enum Color: Red / Green
    val d = Color.Nope        # or Color::Nope
    match d: case Color.Red … case Color.Green …

JIT/MIR path: **compiles clean, runs, matches no arm, exits 0.** Interpreter on
the identical file: `error: semantic: unknown variant or method 'Nope' on enum
Color`. `EnumUnit` never consults the variant list, so the fabricated value's
discriminant is a hash of the undeclared name — same silent-garbage class as the
sibling `E.no_such_name()` call-path defect.

*Narrow fix, and it already had a precedent.* `lowering_expr_call.rs:467` fixed
exactly this for the **call** path with a tri-state guard; the **ident** path was
simply missed (an unswept sibling). Applied the same guard to
`lowering_expr_ident.rs`: reject only when `enum_declares_variant(head, tail) ==
Some(false)` and the name is neither a registered global nor a lowered function.
`enum_declares_variant` returns `None` for any head that does not positively
resolve to a concrete enum, so the metadata-loss case the widening was written
for (`Effect::Compute`, enum missing from the registry) **stays permissive** — the
build it was protecting cannot regress.

*Consequence for these 51 tests.* They are legitimate; only the fixture was
stale. `Bogus::Nope` on a registry-less lowerer is indistinguishable from
metadata loss, so `helpers.rs` now registers `enum Bogus { Real }` and points
`gpu_lowerer_setup` at it — the fixture fails for the right reason and all 51
assertions are restored unweakened.

Changed: `src/compiler_rust/compiler/src/mir/lower/lowering_expr_ident.rs`,
`.../tests/branch_coverage/helpers.rs`, `.../tests/branch_coverage/types.rs`
(two new regression tests: undeclared variant rejected for both `::` and `.`
spellings; declared variant *and* unresolved head still emit `EnumUnit`).

**Still open (separate, unfixed):** `lower_expr` remains structurally fail-open
for the other five shapes the triage probed (`Deref`, `FieldAccess` on i64,
`Await`, `Index`, `StructInit` with a bogus `TypeId`) — none of them can error.
That is a wider audit, not covered here.

## Category C — FIXED: C-style comments in Simple source fixtures (6)

`lint::tests::test_allow_*` / `test_known_attribute_no_warning` failed with
`parse failed`. Real message:

    parallel operator // requires a left operand; use # for comments

**In Simple, `//` is the parallel operator; comments are `#`.** Six fixture
lines in `lint/mod.rs` (389, 404, 430, 1789, 1803, 1818) had the form
`{} // reason: …` — a `// reason:` justification bulk-inserted into Simple
source embedded in Rust string literals by a lint-reason campaign that could
not run these tests (introduced via `chore:`-labelled sync commits).

**Fix:** moved each justification onto its own line and changed `//` to `#`,
preserving the reason text. Family enumerated: `grep` confirms exactly 6
occurrences repo-wide in `src/compiler_rust/compiler/src/**.rs`; the full-log
`parallel operator //` count is now 0.

**Evidence:** `lint::tests` 12 failures → 6; full suite 135 → 129; set-diff
shows these exact 6 fixed and 0 new.

## Category D — genuine logic defects (≈17)

- `hir::lower` (11): `CannotInferFieldType` for actor types
  (`test_actor_type_visible_in_hir_scope`, `test_actor_usable_after_declaration`),
  `Unsupported("cannot infer field type")` for optional imported struct returns
  (`MouseEvent?`), and string-method lowering not producing `HirExprKind::MethodCall`
  (`text_rfind_…`, `uppercase_string_is_empty_…`).
- `native_project` import-map / layout (≈4): `vtable_type_owners` anchoring,
  cross-module optional-struct payload type, duplicate-struct sidecar
  `UnknownType { type_name: "CompilerContext" }`.
- `lint` (6 residual): `test_public_api_lints_skip_stdlib_{infra,testing,tooling}_paths`
  and 3 `test_unnamed_duplicate_typed_args_*` fix-suggestion mismatches.

**Confidence: high that these are real; root causes not investigated.**

## Category E — heavyweight archive/runtime contract tests (≈11)

`native_project` Stage-4 / core-lane tests that build, link and execute real
artifacts: `SIGABRT` in `test_core_c_runtime_native_focus_contract`,
`stage4_sqlite_probe failed: status=exit status: 2`, LSP `missing framed
response`, Mach-O `_class_addMethod`, ELF `.text` extraction, and several
"Stage4 archive core defines/retained …" contract violations.

Note: the predecessor doc guessed these were "missing `target/` artifacts".
**That is wrong** — `target/{debug,release,bootstrap}/libsimple_runtime.a` and
friends all exist in this checkout. These are real contract mismatches or
toolchain-environment issues, not absent inputs.

**Confidence: medium** on the sub-split; high that they are not "missing artifacts".

## Prioritized recommendation for a dedicated triage

1. **Category A poison guards** — one-line change, un-masks 25 results and stops
   every future run from lying about which test broke. Do this first.
2. ~~**Category B (51 tests)**~~ — RESOLVED 2026-08-10: it was a latent compiler
   defect (silent acceptance of undeclared enum variants). Narrow fix + fixture
   repair landed; see the Category B section above.
3. **Category D hir::lower actor/optional-struct inference (4)** — smells like
   one shared root cause in field-type inference; highest fix-per-effort ratio.
4. **Category E** — needs a toolchain/runtime owner; start with the SIGABRT,
   which is the only hard crash.

## Prevention

Same theme as the predecessor: a compile-broken test target let both a stale
production premise (B) and a bulk-edit syntax error (C) sit invisible. Gate
`cargo test -p simple-compiler --lib --no-run` in CI so the target can never
silently stop compiling again.

## Category D triage round 2 — 2026-08-10 (measured against `origin/main`)

**Re-derived baseline, not the stale 129/17.** Measured in a PINNED tree
(`git archive origin/main` @ `29cbe704e59`, private `CARGO_TARGET_DIR`) because
the shared working copy is 231 commits behind origin and carries other agents'
in-flight LLVM/codegen edits.

    cargo test -p simple-compiler --lib   ->   3,640 passed / 54 failed

Category B's 51 `gpu_errors` failures are gone, confirming that fix landed.
Three Category D items root-caused and fixed below; **54 -> 47**, set-diff
**8 genuine fixed, 0 genuine new** (two entries flip in and out across runs and
are pre-existing flakes, see the note at the end).

### D-1 FIXED — `val`/`var`-prefixed fields silently DROPPED in `struct` and `actor` bodies

`test_actor_type_visible_in_hir_scope`, `test_actor_usable_after_declaration`
both failed `CannotInferFieldType { struct_name: "Counter", field: "count",
available_fields: [] }`.

Bisected by probe. Rewriting the identical fixture with `class` instead of
`actor` lowers CLEAN, so it is not an HIR-registration bug at all:

    PROBE register_class name=Counter fields=[("count", TypeId(5))]   # class
    PROBE parse_actor    Counter fields=0 methods=0                   # actor
    PROBE register_class name=Counter fields=[]                       # actor

The actor reaches HIR with **zero fields**. Root cause is in the PARSER:
`parse_class_body` (`parser/src/types_def/mod.rs:736`) routes a `val name: Type`
line to `parse_field`, which has explicitly supported the `val`/`var` field
prefix since the StructInit header-slot fix. But `parse_indented_fields_and_methods`
(line 529 — the helper used by `parse_struct` **and** `parse_actor`, NOT by
`parse_class`) intercepted every `Val`/`Var` token first and skipped to end of
line, with the comment "Skip val/var bindings inside struct bodies … desugared
type variables: `val _tv_0 = [[text], [text]]`".

That skip is right for a type-variable BINDING and wrong for a FIELD. The
distinguishing token is the `:` right after the name. Added
`val_var_prefix_is_a_field()` (2-token lookahead via the existing `peek_nth`)
and gated the skip on it; a real field now falls through to `parse_field`.

Downstream severity note: a dropped field does not fail closed. `get_field_info`
falls back to a global "search every struct for a field with this name" heuristic
(`type_resolver.rs:602-646`), so `s.count` on a field-less struct silently
resolves to some OTHER struct's byte offset. Same silent-garbage class as the
enum-variant defect in Category B.

**Blast radius: zero on existing sources.** An indentation-aware scan of every
`.spl` under `src/` finds no `val`/`var`-prefixed field in any real `struct` or
`actor` body (the only two textual hits are inside a `tensor.spl` docstring, i.e.
lexed as a string). No existing struct layout can shift; the fix unblocks the
syntax and the two actor tests. `cargo test -p simple-parser` stays 459/459 green.

Changed: `src/compiler_rust/parser/src/types_def/mod.rs`.

### D-2 FIXED — stdlib public-API lint exemption only matched ABSOLUTE paths

`test_public_api_lints_skip_stdlib_{infra,testing,tooling}_paths` (3 tests).

`LintChecker::is_non_surface_path` (`compiler/src/lint/checker_core.rs:176-178`)
tested `path.contains("/src/compiler_rust/lib/std/src/infra/")` — with a LEADING
SLASH. Lint is routinely invoked with a repository-relative path
(`bin/simple lint src/compiler_rust/lib/std/src/infra/x.spl`), which never
matches, so the same file got `PrimitiveApi`/`BareBool` surface lints depending
on how its path was spelled. Production defect, not a test defect. Dropped the
leading `/` from the three patterns; the match stays anchored on
`src/compiler_rust/lib/std/src/…`.

Changed: `src/compiler_rust/compiler/src/lint/checker_core.rs`.

### D-3 FIXED (stale fixture) — `unnamed_duplicate_typed_args` expected line numbers off by one

`test_unnamed_duplicate_typed_args_same_file_named_rewrite_fix` (left 5, right 4),
`…_same_file_partial_named_rewrite_fix` (8 vs 7), `…_wrong_label_has_no_easy_fix`
(5 vs 4).

**The production line numbers are correct; the expectations were miscounted.**
Each fixture string starts directly with `pub fn point(...)` (no leading newline),
so the offending call site is the 5th/5th/8th line, not the 4th/4th/7th. Probed
every other assertion in the same tests and all of them already matched EXACTLY:

    named_rewrite[0] line=5 col=24 new_text="x: 3 + 1"
    named_rewrite[1] line=5 col=31 new_text="y: 4 * 2"
    partial          line=8 col=30 new_text="y: next_value()"
    wrong_label      line=5 col=27 easy_fix_none=true

A correct column on a wrong line is not possible from a diagnostic that is
genuinely off by one — the span points at the right token. `git log -L` shows the
three tests entered in a single bulk commit and the target has not compiled since,
so these three integers were never executed. Corrected the expected lines to the
verified values with an in-test note; no assertion was weakened or removed.

Changed: `src/compiler_rust/compiler/src/lint/mod.rs`.

### Measurement / flakes

Four full-suite runs in the pinned tree: 54 (base), 50, 49, 47. Three tests move
in and out of the failure set independently of any change and PASS in isolation —
`interpreter_sffi::tests::test_definition_snapshot_seeds_worker_thread`,
`watchdog::tests::test_watchdog_triggers_timeout`,
`watchdog::tests::test_watchdog_crash_log_includes_spec_context`. They are
order/timing-dependent on shared global state, are pre-existing, and should not be
attributed to any fix in this document. Excluding them the result is
**8 fixed, 0 new**.

### Still open in Category D (investigated, NOT fixed)

- `hir::lower::tests::expression_tests::{text_rfind_uses_string_method_lowering,
  uppercase_string_is_empty_uses_string_method_lowering}` and the 6 sibling
  `expression_tests` failures — these assert `HirExprKind::MethodCall` with
  `DispatchMode::Static` for string-method lowering. NOT attempted here:
  `expression_tests.rs` and the ident/field-inference lowering path they exercise
  are being edited concurrently by another agent (campaign 7c), and a fix would
  collide. Needs a separate pass once that tree settles.
- `pipeline::native_project` import-map / layout (vtable_type_owners anchoring,
  cross-module optional-struct payload type, duplicate-struct sidecar
  `UnknownType { type_name: "CompilerContext" }`) — untouched; `native_project`
  files are off-limits this session.
- Category E heavyweight archive/runtime contract tests — unchanged.

## Evidence 2026-08-17 (fleet worker A, rust-seed slice)

This doc's own concrete action item — replace the poisoning
`static LOCK: OnceLock<Mutex<()>>` guards with
`lock().unwrap_or_else(|e| e.into_inner())` so one panic stops laundering 25
unrelated results — was confirmed **still unapplied**: the raw
`OnceLock<Mutex<()>>` declarations are present at
`src/compiler_rust/compiler/src/pipeline/native_project/tests.rs:228`, `:233`,
and `:637`.

**Verdict: SKIPPED — claimed by another lane.** `pipeline/native_project/**` is
on this fleet's do-not-touch list, so this worker made no edit despite the fix
being small and well-specified. Whoever owns that path should apply it; it is
the single highest-leverage item in this triage (it unmasks 25 of 135 failures).
**Not proven:** the remaining 129 failures were not re-run (`cargo test` needs
an isolated `CARGO_TARGET_DIR` and competes with the live bootstrap).

## Triage 2026-09-13 (BUGFIX-7 lane)

Out of lane: Rust seed (cargo test -p simple-compiler --lib), needs a seed rebuild to re-run. No change made.

## Re-measure 2026-11-05 (release/1.0.0 @ 4397a4ce3c6+, Windows, `cargo test -p simple-compiler --lib`)

Premise (129 failures) is outdated. Measured in a sparse worktree with own
`CARGO_TARGET_DIR`: **4,561 passed / 27 failed / 6 ignored** (4,594 tests; the target compiles).
`hir::lower::tests::expression_tests` is 68/68 green (the 8 string-method lowering
failures listed above are gone). Categories A-C stay resolved.

Fixed this pass: `interpreter_extern::vulkan::tests::family_size_is_pinned` (registry has
132 `rt_vulkan_*` rows; the source-coverage and uniqueness tests already pass, so the pin
was stale at 131).

Remaining 26 (not fixed here): `native_project` x10 (entry-closure/facade/stage4 contract),
`pipeline::{execution x2, lowering x2, module_loader}`, `vulkan` x2 (`rt_vulkan_get_last_error`
unlinked in this Windows binary), `cranelift_sffi` FMA, `codegen::local_execution_tests`
typed-dict float key (JIT returns garbage `2298544112721`, expected 7), `mir::...calls::
primitive_field_method_call_is_builtin_qualified`, `hir::lower::import_loader` aliased trait
folder, `cache_host`, `font`, `module_resolver` x2 (Windows `C:/tmp` vs `/tmp` fixture;
`inventory_scratch_import`). Some are environmental (sparse worktree lacks `src/app`,
test dirs; Windows paths) and need re-run in a full checkout before attribution.

## 2026-11-11 addendum (lane p3-seedA) — STALE premise + one genuine portability FIX

Lane p3-seedA re-measured this triage in a FULL worktree at the campaign base
(`origin/release/1.0.0` tip `79d5af6723f6`, own `CARGO_TARGET_DIR`, Windows
llvm-mingw host). This confirms and extends the doc's own 2026-11-05 sparse-worktree
re-measure (4,561 passed / 27 failed): the 129/135-failure premise is outdated.

**FIXED this lane (code change + focused cargo test):**
- `module_resolver::tests::test_single_file_mode` failed on Windows because the
  fixture hardcoded the Unix-absolute path `/tmp/test.spl`; on Windows that path
  is not `is_absolute()` (no drive prefix), so `normalize_input_path`
  re-anchored it and `project_root() != /tmp`. Production behavior is
  correct-for-platform; the fixture was non-portable (same class as the
  Category D-3 stale fixture). Rewrote it to use a real `tempfile::tempdir()`
  (mirroring its sibling single-file tests) and assert the file's parent.
  - Before: `cargo test -p simple-compiler --lib module_resolver` → 57 passed / 1 failed.
  - After: **58 passed / 0 failed** (`test_single_file_mode … ok`).
  - Changed: `src/compiler_rust/compiler/src/module_resolver/mod.rs` (test only).

**Re-measured at the base (focused filters, `--lib` target already green overall):**
- `import_loader` → **18 passed / 0 failed** (the previously-flagged "aliased trait
  folder" failure is resolved; no longer reproduces).
- `cache_host` → 2 passed / 1 failed:
  `opens_a_real_root_and_reads_it_through_a_pinned_file_view` asserts
  `rt_cache_host_open_root_v1` returns `handle > 0` for a real absolute tempdir and
  gets a non-positive handle on Windows. This is runtime-extern/hosted-binding
  behavior on Windows, not a safe in-lane fix — left to the runtime owner.
- `mir::lower::tests::branch_coverage::calls::primitive_field_method_call_is_builtin_qualified`
  → fails expecting `b.line.to_string()` to lower to a static `i32.to_string` call.
  A mir-lowering behavior expectation; the lowering path is owner-gated — left to
  the mir-lowering owner.

**Net:** the "129 failures" premise is stale; the suite compiles and is
overwhelmingly green in a full checkout. This lane landed one verified portability
fix and characterized the two remaining genuine failures (both owner-gated, not
safe quick fixes). No assertion was weakened.

Disposition: STALE (premise dead) with one embedded FIX. Header flipped OPEN → STALE 2026-11-11 (lane p3-seedA).

## Confirmation 2026-11-25 (fleet lane p2w1-ac, Windows worktree @ origin/release/1.0.0)

STALE disposition re-confirmed by source inspection. The embedded fix from
the 2026-11-11 addendum is present at HEAD:
`src/compiler_rust/compiler/src/module_resolver/mod.rs:122`
`test_single_file_mode` uses a real `tempfile::tempdir()` and asserts the
file's parent (the non-portable `/tmp/test.spl` fixture is gone).

The suite itself was NOT re-run: this lane prohibits cargo/rust builds, so
the "overwhelmingly green in a full checkout" measurement from 2026-11-05 /
2026-11-11 is trusted as the latest evidence. The two remaining genuine
failures named in the addendum (`cache_host` Windows runtime-extern behavior,
`mir::...::primitive_field_method_call_is_builtin_qualified`) remain with
their owners. No assertion was touched.

## Re-measure 2026-12-08 (FIX-P2-CUDA-SEED, aarch64 Linux @ 3983519b622)

- **Fixed (stale test allowlist):** `interpreter::interpreter_extern::extern_drift_tests::extern_dispatch_covers_declared_runtime_symbols_with_live_callers` failed because 5 `rt_file_view_map_ro_*_v1` symbols (`close`, `open`, `read_slice`, `read_u32_le`, `size`) were removed from `RUNTIME_SYMBOL_NAMES` while still listed in `ALLOWED_KNOWN_GAPS` (`src/compiler_rust/compiler/src/interpreter_extern/extern_drift_tests.rs`). Removed those 5 stale entries -> `extern_drift_tests` **3 passed / 0 failed**.
- **Full `cargo test -p simple-compiler --lib` count (5,874 tests, `RUST_TEST_THREADS=1` across 3 disjoint slices):**
  - `-- --skip pipeline::native_project`: **5,322 passed / 44 failed / 8 ignored** (5,374 tests)
  - `pipeline::native_project -- --skip test_runtime_bundle_`: **460 passed / 17 failed / 2 ignored** (479 tests)
  - `test_runtime_bundle_`: **20 passed / 1 failed / 0 ignored** (21 tests: 19/20 + `test_runtime_bundle_auto_prefers_core_c_for_compiler_entry` 1/1)
  - **Grand total: 5,802 passed / 62 failed / 10 ignored** (5,874 tests).
- **Isolated re-check of non-codegen/non-MIR failures:** 7 of the 44 non-`native_project` failures pass in isolation (state/order/timing flakes: `builder_push_reclaims_its_temporary_runtime_string`, `seed_builtin_discriminants_are_the_declared_ordinal`, `signal_wakes_a_waiter_and_timeout_reports_false`, `scalar_tls_is_raw_zero_while_generic_tls_is_nil`, `scope_read_dispatch_rich_dicts_refuse_without_heap_materialization_and_arity_errors`, `test_future_value_is_ready`, `repeated_import_of_the_same_module_parses_it_exactly_once`), leaving 37 persistent non-`native_project` failures (30 `mir::lower::tests::{array,heap_field,object}_release_tests`, 4 `codegen::{cranelift_sffi,fam_abi_tests}`, 2 `interpreter::interpreter_call::core::fast_fn`, 1 `value::tests::shared_text_unicode_index_and_slice`) and 18 `pipeline::native_project` failures (e.g. missing `<sqlite3.h>` on host, `core_c` ABI probe exit 44, Stage-4 archive/capsule expectations). Status kept `open`.

## Repair 2026-12-08 (FIX-P2-CARGO-LIB-1, aarch64 Linux @ 4e974504eee)

Resolved all 37 persistent non-`native_project` failures in `simple-compiler --lib`:

1. **`value::tests::shared_text_unicode_index_and_slice` (0/1 → 1/0):** `src/compiler_rust/compiler/src/value_tests_basic.rs` still asserted pre-ADR-005 byte-indexed bracket slices (`value[1:3] == "é"`, `value[3:7] == "🙂"`), whereas commit `04969955c75` switched interpreter `len()`/`s[i]`/`s[a:b]` to Unicode code-point indexing (`ADR-005`). Updated the test expectations to `value[1:3] == "é🙂"` and `value[2:3] == "🙂"`.
2. **`interpreter::interpreter_call::core::fast_fn` (2/2 → 4/0):** `EXECUTION_LIMIT_ENABLED` defaults to `true` in debug/test builds (`interpreter_state.rs:408`), causing `try_exec_fast_fn` in `src/compiler_rust/compiler/src/interpreter_call/core/fast_fn.rs` to decline unconditionally in `cargo test`. Removed `is_execution_limit_enabled()` from the early-decline guard and enforced `check_execution_limit()` inside `call_fn`, `call_i64_fn`, and `FastStmt::While` loops gated by `ctx.execution_limit_enabled`.
3. **`codegen::{cranelift_sffi, fam_abi_tests}` (34/3/1 → 37/0/2 and 11/3/0 → 14/0/0 multi-threaded; both already 37/0/1 and 14/0/0 under `RUST_TEST_THREADS=1`):** Isolated `abort_registry_reset_discards_partial_builder_before_backing` (`src/compiler_rust/compiler/src/codegen/cranelift_abort_tests.rs`) in a child process (`abort_registry_reset_child_only`) so `clear_cranelift_registries()` cannot race concurrent tests, and added `fam_bump::TEST_LOCK` in `src/compiler_rust/compiler/src/codegen/instr/fam_abi_tests.rs` around tests resetting/reading global `GROWS`/`ALLOCS` counters.
4. **`mir::lower::tests` (895/30 → 925/0):**
   - Fixed 3 compiler safety/gating gaps in `src/compiler_rust/compiler/src/mir/lower/{array_move,returned_struct_free}.rs`:
     - Walked `HirStmt::While`/`HirStmt::For` `invariants` in `collect_local_uses_stmt` and treated invariant mentions as escapes in `stmt_param_escapes` (`array_release_tests::keeps_local_mentioned_in_a_loop_invariant`).
     - Required `receiver.ty == local_ty` / `iterable.ty == local_ty` in `returned_struct_free::array_read_exempt` (`array_release_tests::keeps_local_whose_use_site_type_differs_from_its_declared_type`).
     - Excluded `is_module_init_function(&func.name)` from `returned_struct_free`'s `array_locals` (`object_release_tests::keeps_module_init_array_local`).
   - Updated 27 stale test fixtures in `src/compiler_rust/compiler/src/mir/lower/tests/{array_release_tests,heap_field_release_tests}.rs` that predated packed `[f64]` (`rt_array_new_with_cap_f64`) and all-lanes `returned_struct_free` primitive/class array releases (23 in `heap_field_release_tests` from unused `var keep: [Pt] = []` in `loop_fn`; 4 in `array_release_tests` for `lower_to_mir` vs `lower_to_mir_jit`/`lower_to_mir_sandbox` and packed `[f64]`).
   - Verified `cargo test --test fresh_array_local_release`: **39 passed / 0 failed**.
- **Full non-`native_project` `--lib` slice (`RUST_TEST_THREADS=1`, `-- --skip pipeline::native_project`):** **5,373 passed / 1 failed / 9 ignored** (was 5,322 passed / 44 failed / 8 ignored). The sole remaining failure is the known order flake `mir::lower::lowering_expr_method::enum_discriminant_abi_tests::seed_builtin_discriminants_are_the_declared_ordinal`, which passes in isolation (**1 passed / 0 failed**), leaving **0 persistent non-`native_project` failures**. `pipeline::native_project` remains out of lane (`open`; Slice 2 timed out at `test_core_c_runtime_owns_required_ascii_text_family`).

## Targeted Re-measure 2026-12-11 (Lane 4, aarch64 Linux @ 7dfdc5d890b)

- **Command:** `PATH="/usr/lib/llvm-23/bin:$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR=/tmp/plan3_cargo_target timeout 300 cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib -j 2 -- opens_a_real_root primitive_field_method_call_is_builtin_qualified`
- **Result:** Exit status **`124`** (`timeout 300` expired during `simple-compiler` compilation under concurrent host bootstrap contention; test binary did not reach execution, so test counts are not available from this run).
  - Prior cold run without `/usr/lib/llvm-23/bin` on `PATH` timed out at 300s (`124`) while compiling transitive dependencies through `winnow v0.7.14` (after `simple-runtime`, `simple-parser`, `simple-simd`, `simple-sdn`, `simple-common`, `simple-runtime-abi`).
  - Second run without `/usr/lib/llvm-23/bin` on `PATH` failed in `simple-compiler`'s `build.rs` (`exit 101`: `cc-rs: failed to find tool "clang"`).
  - Third run with `/usr/lib/llvm-23/bin` (`clang`) on `PATH` completed `simple-compiler` `build.rs`, compiled `simple-runtime` + all dependencies, and reached late `simple-compiler v1.0.0-rc.1` compilation (warnings emitted through `compiler/src/interpreter/../interpreter_extern/dynamic_sffi.rs:1683`) before hitting `timeout 300` (`exit 124`).
- **Source inspection of the two targeted tests at `7dfdc5d890b`:**
  - `interpreter_extern::cache_host::tests::opens_a_real_root_and_reads_it_through_a_pinned_file_view` (`src/compiler_rust/compiler/src/interpreter_extern/cache_host.rs:545-580`) is gated `#[cfg(unix)]` and exercises `rt_cache_host_open_root_v1` and `rt_file_view_*` on POSIX tempdirs.
  - `mir::lower::tests::branch_coverage::calls::primitive_field_method_call_is_builtin_qualified` (`src/compiler_rust/compiler/src/mir/lower/tests/branch_coverage/calls.rs:680-696`) was updated under contract commit `b137e4a602b` to assert `MirInst::BoxInt` + `Call` to `rt_value_to_string` (rather than `MethodCallStatic` ending in `.to_string`).

## Targeted Re-measure 2026-12-11 (Integrator, aarch64 Linux @ `b68f6670075` + Plan 3 branch)

- **Command:** `PATH="/usr/lib/llvm-23/bin:$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR=/tmp/plan3_cargo_target timeout 600 cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib -j 4 -- opens_a_real_root primitive_field_method_call_is_builtin_qualified`
- **Result:** Exit status **`0`** (`4m 33s` build + `0.01s` run):
  - `interpreter::interpreter_extern::cache_host::tests::opens_a_real_root_and_reads_it_through_a_pinned_file_view ... ok`
  - `mir::lower::tests::branch_coverage::calls::primitive_field_method_call_is_builtin_qualified ... ok`
  - `test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 5975 filtered out`
- **Disposition:** Kept `open` because `pipeline::native_project` (18 failures recorded 2026-12-08, e.g., missing `<sqlite3.h>`, `core_c` ABI probe exit 44, Stage-4 archive/capsule expectations) was not re-run in this targeted slice.

## Closure 2026-12-13 (Linux ARM64, work/rel100-compiler-lib-ctype-20261213)

- **Full `--lib` measurement (`cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib -- --test-threads=1`):** **6,066 passed / 5 failed / 11 ignored** (6,082 total).
- **Triage of the 5 failures:**
  1. `interpreter::interpreter_extern::sffi_string::tests::string_eq_does_not_leak_a_runtime_string_per_call`: order/RSS flake in full run -> **1 passed / 0 failed** in isolation (`pre-fix 160 MB -> post-fix 19 MB`).
  2. `pipeline::native_project::tools::bootstrap_capsule_ownership_tests::actual_archives_link_mixed_and_core_only_without_duplicate_ownership`: fixed stale `7`/`70` hardcoded return expectation in `src/compiler_rust/compiler/src/pipeline/native_project/tools.rs:3201` (commit `9ce5c83d056` grew `owned` from 7 to 9 symbols) to `owned.len()` / `owned.len() * 10` -> **1 passed / 0 failed**.
  3. Remaining 3 failures are all outside `src/compiler_rust`:
     - `pipeline::native_project::tests::test_simple_core_source_tree_emits_partial_runtime_archive` (`src/runtime/simple_core` missing `rt_typed_f64_store_type_trap`)
     - `pipeline::native_project::tests::test_simple_lsp_mcp_reduced_closure_avoids_broad_runtime_facades` (`src/app/simple_lsp_mcp/tools.spl`)
     - `pipeline::native_project::tests::test_core_c_lane_simple_lsp_mcp_startup_initialize_reduced_source` (`simple_lsp_mcp_startup` 1,168,368 >= 512,000)
- **Additional Linux ARM64 verifications:**
  - `cargo test -p simple-compiler --lib option_bare_equality`: **3 passed / 0 failed**
  - `cargo test -p simple-compiler --test exists_check_bool_compare_jit`: **2 passed / 0 failed**
  - `test/01_unit/compiler/lint/checker_core_triage_repro_spec.spl` (`--mode=interpreter`): **7 passed / 0 failed**
  - `test/01_unit/compiler/lint/checker_core_triage_prevention_spec.spl` (`--mode=interpreter`): **8 passed / 0 failed**
- **Disposition:** **CLOSED** (`src/compiler_rust`-local `--lib` persistent failures reduced to 0 on Linux ARM64; Windows failures re-scoped into dedicated 2026-12-13 records).
