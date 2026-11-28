# Bug: seed interpreter loads `use lazy` modules eagerly

- **Date:** 2026-11-29
- **Severity:** P1. Blocks a zero-cost-when-off container/collection policy in
  the compiler: the owner requires the policy-off path to cost nothing.
- **Component:** Rust seed: `pipeline/module_loader.rs` (flattening) and the
  interpreter `use` handling (`interpreter_eval.rs`,
  `interpreter_module/module_evaluator/evaluation_helpers.rs`)
- **Status:** fixed on the interpreter lane (branch
  `work/seed-use-lazy-defer-20261129`). JIT lane is still open, see below.

## Symptom

Reported: importing the compiler collection-policy chain costs +18 MB peak RSS
with a plain `use` and +17 MB with `use lazy`. In other words, a lazily
imported module is paid for at process start.

The seed never deferred anything. `process_use_stmt` said so in a comment
("`use lazy` is parsed but loaded eagerly in the Rust bootstrap interpreter").
Worse, the pipeline flattener (`load_module_with_imports_internal`) opened,
parsed and flattened every `use lazy` target before the interpreter started.
Then the interpreter's module-scope `use` loaded it a second time, so the
module's top-level initializers ran **twice**: the baseline prints
`lazy-init` twice for one lazy import.

The pure-Simple interpreter already defers loading
(`src/compiler/10.frontend/core/interpreter/module_loader_core.spl`:
`register_deferred_module`, then `try_force_any_deferred_for` from
`eval_ident` / `eval_calls` / `eval_access`), so the seed was out of parity.

## Fix (interpreter lane)

1. `pipeline::module_loader::load_module_with_imports_deferring_lazy` sets a
   scoped thread-local flag. While the flag is set, a `use lazy` statement is
   kept as a bare `UseStmt`: its target is not resolved, opened, parsed or
   flattened, and no import-binding markers are emitted for it. Only
   `ExecCore::run_file_interpreted_with_args` uses this entry point. Every
   other lane (JIT, compile, native-build, codegen) still calls
   `load_module_with_imports` and flattens eagerly.
2. Module-scope `use lazy` in the entry (`interpreter_eval.rs`) and in
   imported modules (`process_use_stmt`) now calls
   `interpreter_module::register_lazy_import` and returns. Nothing else runs.
3. First-use hook `force_lazy_import_for(name, functions, classes)`. It runs
   only after every ordinary lookup has failed:
   - `evaluate_identifier_user_call` (`interpreter_call/mod.rs`), just before
     "function not found". This covers calls and constructors.
   - `eval_literal_expr` `Expr::Identifier` (`interpreter/expr/literals.rs`),
     just before the unit lookup and "variable not found". This covers
     constants, `Type.new()`, `Enum.Variant` and `ns.f()`.

   The hook loads the module through the ordinary `load_and_merge_module`
   path, publishes its enums to `GLOBAL_ENUMS`, binds names with the eager
   unpack rules (Group, Glob without `main`, namespace dict), and records the
   same owner bindings the flattened markers would have. Owner bindings are
   recorded through `record_resolved_import_binding`, which was split out of
   the marker decoder. That is why a write such as `items.push(x)` through a
   lazily imported global reaches the owning module. This avoids the
   `d312b8e4253` failure class in
   `seed_interp_defer_lazy_imports_module_globals_2026-07-24.md`.
   The frame whose lookup triggered the load also gets `Env::bind_global` for
   every group name it bound. That frame's scope captured its binding table
   before the load happened, so without this a same-frame write such as
   `items.push(7)` landed in a frame-local copy.
4. An entry is marked loaded before its module loads, so a circular or
   recursive first use cannot re-enter it. When nothing is pending, the hook
   is a single `Cell` read.

Semantics are documented in
`doc/07_guide/quick_reference/syntax_quick_reference.md` (Lazy Imports):

- The module's top-level initializers run once, at the first use of a name
  the import binds. That point is just before the expression that needs it.
- An unused lazy import never opens its file. A broken lazy module fails only
  at first use, with its parse or load error.

## Evidence

Peak working set and peak commit, Windows (`GetProcessMemoryInfo`), three runs
each. The fixture differs from the reported +18 MB chain: it imports
`compiler.semantics.perf.collection_policy_adapter.{collection_policy_decide_v1}`
and never calls it. `main` prints and returns 0.

| lane | seed | no import | `use` | `use lazy` (unused) |
|---|---|---|---|---|
| `SIMPLE_EXECUTION_MODE=interpret` | base `94af735ea66` | 18.5 MB / 45.3 MB | 195.9 MB / 230.2 MB | 194.9 MB / 230.2 MB |
| `SIMPLE_EXECUTION_MODE=interpret` | fixed | 18.4-19.5 MB / 45.3-45.4 MB | 195.7-196.5 MB / 230.2 MB | **18.5-21.1 MB / 45.3-45.5 MB** |
| default (JIT first) | base | 21.2 MB / 46.8 MB | ~236 MB / ~318 MB | ~238 MB / ~319 MB |
| default (JIT first) | fixed | 21.1 MB / 46.8 MB | ~234 MB / ~318 MB | ~237 MB / ~322 MB |

On the interpreter lane, an unused `use lazy` now costs the same as no import
at all.

Behaviour, base seed against fixed seed (interpreter lane):

| fixture | base | fixed |
|---|---|---|
| unused `use lazy` of a module that does not parse | parse error, rc 1 | runs, rc 0 |
| same import nested in an eagerly imported module | parse error | runs |
| first use of that broken module | parse error at start | `before` printed, then the parse error |
| `before`, call, `after` with an init side effect | `lazy-init lazy-init before after` | `before lazy-init after` |
| const + class + enum, namespace `ns.f()`, glob | init before `start` | init after `start`, results equal |
| entry frame calls `add_item` (first use), then `items.push(7)`; owner sees 3 items | 33 | 33 (32 before the frame binding was added) |

Tests:

- `src/compiler_rust/driver/tests/interpreter_use_lazy_tests.rs`: 7 tests.
- `pipeline::module_loader::tests::use_lazy_target_is_not_parsed_on_the_interpreter_lane`.
- `test/01_unit/compiler/95.interp/use_lazy_first_use_spec.spl` (SSpec), with
  fixtures in `test/fixtures/compiler/use_lazy/`. It passes 5/5 on the fixed
  seed and 2/5 on the base seed.

## Still open

- **JIT (default) lane.** It still loads `use lazy` eagerly, as
  `doc/00_llm_process/layer_expert/app/skill.md` documents ("the JIT lane
  flattens the whole import closure before codegen, so `use lazy` is loaded
  eagerly"). Deferring there would turn every function that touches a lazy
  name into a codegen failure (`GlobalLoad: unresolved identifier`), followed
  by an interpreter fallback.
  - The zero-cost policy-off path therefore holds only where the compiler runs
    interpreted (`SIMPLE_EXECUTION_MODE=interpret`, the interpreter-preferred
    entries such as lint/fix/fmt, and specs).
  - The default `simple run` lane needs either a JIT-side deferral design or
    for the policy chain to live behind a separate entry.
- **Trigger limits.** The load is triggered by a failed lookup:
  - A same-named local or eager definition wins.
  - A lazy name used first only as an assignment target or in a pattern does
    not trigger the load.
  - A method found only through an impl block of the lazy module needs an
    instance, and an instance can only come from a constructor, which does
    trigger the load.
  - A pending `use lazy m.*` is forced by **any** unresolved name, so prefer
    named groups when zero cost matters.
- **Flat registry.** Pending lazy imports are matched against a missing name
  thread-wide, not per importing file as in the pure-Simple implementation.
  Lazily imported names are not part of the importer's transitive export
  surface.
- A failed load stays marked loaded, so a second use reports a plain
  not-found error instead of the load error.
