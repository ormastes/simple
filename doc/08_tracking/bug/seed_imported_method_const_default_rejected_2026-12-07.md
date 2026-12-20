# Seed rejects an imported method's `= CONST` default (release/1.0.0 stage2 unbuildable)

- Canonical ID: `seed_imported_method_const_default_rejected_2026-12-07`
- Status: FIXED in the Rust seed (`imported_call_site_defaults`); the five
  callers also pass the arguments explicitly so a seed built before the fix
  still builds the tree (see "Caller workaround").
- Found on: `release/1.0.0` tip `ca9f412638e`, seed stage2 `native-build`.

## Symptom

```
[native-build] compiled=1893 reused=0 failed=2
src/app/cli/native_build_main.spl: hir: Unsupported feature: call to
`PhaseSpanTrackerV1.finish` omits argument 2 whose default is not a call-site
constant; a cross-module/native call cannot evaluate it, pass the argument explicitly
src/compiler/80.driver/driver_build/direct_fast_path_v1.spl: (same, 4 call sites)
```

Callee (`src/compiler/80.driver/driver_build/phase_span_profiler_v1.spl`):

```
pub const PHASE_SPAN_DEFAULT_MAX_UNATTRIBUTED_BPS_V1: i64 = 500
me finish(now_us: i64 = -1, max_unattributed_bps: i64 = PHASE_SPAN_DEFAULT_MAX_UNATTRIBUTED_BPS_V1) -> PhaseSpanSummaryV1
```

## Root cause

The seed fills an omitted argument in the CALLER, so it admits only
self-contained defaults (`is_fillable_default`). A default that is a bare name
of a scalar-literal `const` is supported by replacing the name with the
callee's literal when the default is RECORDED:

- local callables: `call_site_defaults` (`module_pass.rs`);
- imported free functions: `own_consts` in `register_imported_symbols_from_items`.

Imported METHODS were recorded verbatim in all three places that feed a method
call site, so the bare identifier reached `is_fillable_default` and was rejected:

- `record_imported_method_defaults` / `record_imported_method_names`
  (`hir/lower/import_loader.rs`) -> `fn_param_defaults["Owner.method"]`;
- `extract_callable_defaults` (`pipeline/native_project/imports.rs`) ->
  `global_method_param_defaults`.

The same default on the free function `phase_span_summarize_v1` in the same
file always worked.

## Why PR #15249 (`4bfc90ab3db`) exposed it

That commit did not touch `finish()`. Before it, `direct_fast_path_v1.spl` was
the only importer of `phase_span_profiler_v1`, and nothing in the
`src/app/cli/main.spl` entry closure imported `direct_fast_path_v1` (only
specs did), so `--entry-closure` never compiled either file. #15249 added
`use ...direct_fast_path_v1` and `use ...phase_span_profiler_v1` to
`native_build_main.spl` plus one new `phase_tracker!.finish()` call, which
pulled the four older `tracker.finish()` calls into the stage2 closure.

## Minimal reproduction

`owner/tracker.spl`:

```
pub const DEFAULT_BPS: i64 = 500
pub class Tracker:
    total: i64
    static fn start() -> Tracker:
        Tracker(total: 1)
    me finish(now_us: i64 = -1, max_bps: i64 = DEFAULT_BPS) -> i64:
        self.total + now_us + max_bps
pub fn summarize(total: i64, max_bps: i64 = DEFAULT_BPS) -> i64:
    total + max_bps
```

Seed `native-build --entry-closure` of a `main.spl` that calls
`Tracker.start().finish()`:

| seed | `summarize(1)` only | `t.finish()` |
|---|---|---|
| before (`c688899df5f4`) | builds, prints `summarize=501` | `call to Tracker.finish omits argument 2 ...` (rc=1) |
| after (`f4d464f8da5f`) | `summarize=501` | builds, prints `finish=500` |

## Fix

`imported_call_site_defaults` (`module_lowering/flatten_global_owner.rs`) is
the one substitution used by the imported free-function arm and by the three
method sites above. Guards are unchanged from the function lane: a sibling
parameter or a same-named function shadows the const; a non-literal or
duplicated const and a const the callee merely imports stay rejected.

Specs (`hir/lower/tests/imported_default_metadata_tests.rs`):
`imported_method_const_default_fills_callee_literal` (red before the fix,
`omits argument 2`), `imported_method_non_literal_or_shadowed_const_default_still_errors`.

## Caller workaround

`native_build_main.spl` and `direct_fast_path_v1.spl` pass
`finish(-1, PHASE_SPAN_DEFAULT_MAX_UNATTRIBUTED_BPS_V1)` — the declared
defaults, spelled out — so lanes holding a seed built before this fix can
build the tree. The public defaults on `finish()` are unchanged. The explicit
arguments can be dropped once no pre-fix seed is in use.

## Not covered

A default naming a const the callee's module IMPORTS (rather than declares) is
still rejected for imported functions and methods on this lane, as before.

## Follow-up (review of PR #15261)

- `native_import_map_method_const_default_is_callee_literal`
  (`pipeline/native_project/tests.rs`) pins the `build_import_map` /
  `global_method_param_defaults` source, which had no unit spec: instance and
  static methods carry the literal, a merely-imported const stays the bare name.
- Method negatives added: the caller's own same-named const does not leak in,
  a same-named function shadows the const, a const the callee only imports
  stays rejected; a static method is filled.
- Fail closed on a first-wins ambiguity: `fn_param_defaults` is keyed
  `Owner.method`, so two imported files declaring the same `Owner` with
  different `= CONST` values used to fill every omitting call with the first
  registration's literal. `record_imported_method_default_row` now puts the bare
  const name back in a slot the two owners resolve differently, so the call is
  rejected ("not a call-site constant"). Spec:
  `same_named_imported_types_with_different_const_defaults_fail_closed` (red
  before: the call lowered with the first owner's value). Differing LITERAL
  defaults (`= 1` vs `= 2`) on same-named types are still first-wins; that
  predates this bug and is not changed here.
