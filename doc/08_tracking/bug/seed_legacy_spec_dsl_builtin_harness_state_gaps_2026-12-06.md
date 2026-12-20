# Seed interpreter: legacy std.spec.dsl unit spec — builtin-harness state gaps (2026-12-06)

Status: partially fixed (work/fix-seed-dispatch-20261206). The
`ignore_it`/`pending` panic and the hooks family are fixed; the
let/given/shared-examples family and one closure-capture case remain and
keep `test/01_unit/spec/dsl_spec.spl` tagged `@tag:in-development`.

Recorded from the release/1.0.0 Windows sweep (infratools lane tag on
`test/01_unit/spec/dsl_spec.spl`): "seed interpreter splits std.spec.dsl
module state across co-compiled instances (ignore_it/pending panic 'must be
called within a describe or context block' inside a registered group;
declared 29 vs executed 14)".

## Root cause of the recorded symptom (fixed)

The spec unit-tests the legacy vendored `std.spec.dsl`
(`src/compiler_rust/lib/std/src/spec/dsl.spl`), but the seed's Rust BDD
builtin intercepts `describe`/`context`/`it` at Priority 3
(`interpreter_call/bdd.rs::eval_bdd_builtin`) and keeps the current group in
its own Rust harness state. The vendored `pending`/`ignore_it` bodies were
NOT intercepted (`ignore_it` was not even in `BDD_DSL_NAMES`; `pending` with
a trailing block declines when a Simple definition owns the name) and read
the vendored module's `current_group` variable — which nothing set, because
the builtin `describe` never runs the `.spl` body. Result: a panic inside a
registered group, and the `ignore_it` panic aborted the whole run
(declared 29, executed 14).

The vendored `registry.spl` is already retrofitted onto the Rust harness
(`register_group` -> `__bdd_register_group`, `get_all_groups` ->
`__bdd_get_all_groups`), so groups/examples the builtin creates ARE the
registry the spec asserts on — only the group-scoped DSL words were split.

### Fix (bdd.rs)

Calls explicitly bound (via the caller's import binding) to the legacy
vendored `std.spec.dsl` are answered natively by the builtin so all state
lands in the one harness registry:

- `pending`/`pending_it` with a trailing block register a skipped example in
  the current group (`is_skipped = true`).
- `ignore_it` (new `BDD_DSL_NAMES` entry + arm) registers an example tagged
  `ignored`, also skipped unless `RUN_SLOW_TESTS` opts in — mirroring the
  `.spl` body.
- `before_each`/`after_each`/`after_all` mirror the hook into the current
  bridged group's `hooks` field as `Hook.<Variant>(block)`, and `before_all`
  (previously not intercepted at all, deliberately, for the modern family)
  is intercepted only for legacy-bound calls, so
  `ExampleGroup.get_before_each_hooks()` & siblings see them.
- `context` outside any group registers a top-level group (the `.spl` body
  delegates to `describe`).

Non-legacy callers (modern `std.spec`, unbound names) are untouched: every
new path is gated on `caller_binds_legacy_vendored_dsl`.

Regression tests:
src/compiler_rust/compiler/tests/legacy_dsl_pending_ignore_it.rs
(pending-with-block, ignore_it-with-block, nested-group isolation).

## Remaining failures (open; the spec stays tagged)

After the fix the spec runs to completion — `declared>=29 executed=39
passed=25 failed=14` on the fixed debug build (`run` lane, 2026-12-06), from
`executed=14 passed=11 failed=3` plus a run-aborting panic before it. The
pending/ignore_it, hooks, and context-outside-describe its are green. Still
red, each verified on the fixed build:

1. let/given family (`let_lazy`, `get_let`, `given`, `given_lazy`):
   builtin arms keep values in `BDD_LAZY_VALUES`/context-def Rust state; the
   vendored bodies also read `current_group` and the vendored
   `ContextDefinition` objects. Needs the same native-answer treatment or a
   bridged `Given`/`ContextDefinition` mirror.
2. `context_def` / `shared_examples` / `it_behaves_like` /
   `include_examples`: builtin arms store definitions in `BDD_CONTEXT_DEFS`
   / `BDD_SHARED_EXAMPLES` (Rust), while the spec asserts through the
   vendored `registry.spl` `get_context` / `get_shared_examples` — check
   whether those registry functions still read `.spl` module state (unlike
   `register_group` they may not be bridged) and bridge or mirror them.
3. "executes the example block when run": a registered example's stored
   block mutates a COPY of the enclosing `it`'s `var log` (closure capture
   write-back), so `log.len()` stays 0 after `run()`. Independent
   closure-capture defect, not DSL-state.
4. "supports complex nested structure with hooks and examples": composite of
   1–3.

Unblock condition: items 1–2 need the same "answer legacy-bound calls
natively against the harness registry" treatment (or `.spl`-state mirroring)
for the let/given/shared-examples words; item 3 needs the closure-capture
write-back fix and deserves its own bug record if it reproduces outside the
DSL (probe: `var` mutated inside a stored+re-invoked block).
