# Bug: seed interpreter loads `use lazy` modules eagerly

- **Date:** 2026-11-29
- **Severity:** P1. Blocks a zero-cost-when-off container/collection policy in
  the compiler: the owner requires the policy-off path to cost nothing.
- **Component:** Rust seed: `pipeline/module_loader.rs` (flattening) and the
  interpreter `use` handling (`interpreter_eval.rs`,
  `interpreter_module/module_evaluator/evaluation_helpers.rs`)
- **Status:** fixed on the interpreter lane (branch
  `work/seed-use-lazy-defer-20261129`). JIT lane: unnamed imports deferred (2026-12-03), see below.
  Native-build discovery lane: nameless `use lazy` adds no closure edge (2026-12-03), see below.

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
3. Two first-use triggers:
   - **Binding-first**, `force_lazy_import_bound_here`. It runs before the
     ordinary lookup, when the module that is EXECUTING has a pending lazy
     import binding the name. The executing module is identified by the same
     owner key as `lexical_caller_owner`. Hook sites:
     - `evaluate_identifier_user_call` (top);
     - `eval_literal_expr` `Expr::Identifier` (before the env lookup);
     - `evaluate_method_call` and `evaluate_method_call_with_self_update`
       (identifier receiver);
     - `handle_method_call_with_self_update`, the statement path for
       `items.push(x)`.
     - assignment targets (`counter = 5`, `counter += 1`, `items[0] = 9`):
       `lazy_assign_target` in `exec_assignment`, `exec_augmented_assignment`
       and the two `block_execution.rs` assignment arms.

     This trigger is required. Without it, a name that already resolves
     somewhere else never loads the importer's own binding. Two cases
     measured wrong without it:
     - `use lazy a.{make}` in X and `use lazy b.{make}` in Y: Y got `a.make`.
     - A second importer's `items.push(3)` missed the owner. Results were 11
       and 1, against 21 and 2 on base.
   - **Miss-triggered**, `force_lazy_import_for`. It runs after every
     ordinary lookup has failed, just before "function not found" and before
     the unit lookup / "variable not found". It accepts any pending import
     that binds the name.

   A load goes through the ordinary `load_and_merge_module` path. The cache
   hit for an already-loaded module does not re-run its initializers. The
   load then publishes the module's enums to `GLOBAL_ENUMS` and binds names
   with the eager unpack rules (Group, Glob without `main`, namespace dict).
   Globals are published with their LIVE owner value
   (`interpreter::owned_global`), never the export-table snapshot. Publishing
   the snapshot rolled back a list that another importer had already mutated
   (`[10]` reset to `[]`). It then records the same owner bindings the
   flattened markers would have. Owner bindings are the module through the ordinary `load_and_merge_module`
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
   `items.push(7)` landed in a frame-local copy. The frame also gets the live
   value in its overlay. Without it, `counter = 5` on a name the frame does
   not hold fell to `sync_flat_global`, which writes the EXECUTING module's
   store and not the owner's. Base gave 51, 21 and 19 for `=`, `+=` and
   `[i] =`; before this fix the result was 11 or "variable not found".
4. An entry is marked loaded before its module loads, so a circular or
   recursive first use cannot re-enter it. When nothing is pending, both
   hooks are a single `Cell` read. While something is pending, the
   binding-first hook costs one hash lookup per call or identifier.

Semantics are documented in
`doc/07_guide/quick_reference/syntax_quick_reference.md` (Lazy Imports):

- The module's top-level initializers run once, at the first use of a name
  the import binds. That point is just before the expression that needs it.
- An unused lazy import never opens its file. A broken lazy module fails only
  at first use, with its parse or load error.

## Evidence

Peak working set and peak commit, Windows (`GetProcessMemoryInfo`). Two or
three runs per cell, on a shared and loaded host. The fixed rows cover the
builds made during this change; the final seed was re-measured as the last
row. The fixture differs from the reported +18 MB chain: it imports
`compiler.semantics.perf.collection_policy_adapter.{collection_policy_decide_v1}`
and never calls it. `main` prints and returns 0.

| lane | seed | no import | `use` | `use lazy` (unused) |
|---|---|---|---|---|
| `SIMPLE_EXECUTION_MODE=interpret` | base `94af735ea66` | 18.5 MB / 45.3 MB | 195.9 MB / 230.2 MB | 194.9 MB / 230.2 MB |
| `SIMPLE_EXECUTION_MODE=interpret` | fixed | 18.4-19.5 MB / 45.3-45.4 MB | 195.7-196.5 MB / 230.2 MB | **18.5-21.1 MB / 45.3-45.5 MB** |
| default (JIT first) | base | 21.2 MB / 46.8 MB | ~236 MB / ~318 MB | ~238 MB / ~319 MB |
| default (JIT first) | fixed | 21.1 MB / 46.8 MB | ~234 MB / ~318 MB | ~237 MB / ~322 MB |
| `SIMPLE_EXECUTION_MODE=interpret` | final seed | 18.4-18.5 MB / 45.3-45.4 MB | 195.7-196.1 MB / 230.2 MB | **18.5 MB / 45.3-45.4 MB** |

On the interpreter lane, an unused `use lazy` now costs the same as no import
at all.

`simple lint src/lib/common/base_encoding.spl` (the lint entry is
interpreter-forced and `cli_lint_commands.spl` has a `use lazy`) gives the same
result on both seeds: `Lint completed with 0 error(s) and 12 warning(s)`, rc 0
(690 s on base, 554 s on the final seed, on a loaded host). Three existing
`use lazy` specs (`test/01_unit/compiler/driver/`) give identical verdicts on
both seeds: 9/9, 3/3, and 4/7 (the 3 failures are pre-existing).

Other checks, base against final seed:
- `compile` of a hello world: rc 0 on both.
- `native-build` of a hello world: the same pre-existing failure on both.
  `native_build_main.spl` fails HIR lowering with E1003 (`[u8]` into
  `[i64]`, `ResolvedObject.code`). The lane `d312b8e4253` broke therefore
  cannot be exercised end to end on this host.
- `compiler/tests/interpreter_flattened_module_globals.rs`: 32 pass, 4 fail
  on both, with identical values (1111 vs 1122, 10 vs 12, and two panics at
  line 35).

Behaviour, base seed against fixed seed (interpreter lane):

| fixture | base | fixed |
|---|---|---|
| unused `use lazy` of a module that does not parse | parse error, rc 1 | runs, rc 0 |
| same import nested in an eagerly imported module | parse error | runs |
| first use of that broken module | parse error at start | `before` printed, then the parse error |
| `before`, call, `after` with an init side effect | `lazy-init lazy-init before after` | `before lazy-init after` |
| const + class + enum, namespace `ns.f()`, glob | init before `start` | init after `start`, results equal |
| entry frame calls `add_item` (first use), then `items.push(7)`; owner sees 3 items | 33 | 33 |
| X `use lazy a.{make}`, Y `use lazy b.{make}`: `y_make()*10 + x_make()` | 21 | 21 |
| eager importer pushes 10, then a lazy importer pushes 1 and 2 (no rollback) | 33 | 33 |
| a second module's `use lazy g.{items}` then `items.push(3)` | 2 | 2 |
| `Box.new(7).get()` through `use lazy m.{Box}` | 7 | 7 |
| second importer's first use is `counter = 5` / `counter += 1` / `items[0] = 9` | 51 / 21 / 19 | 51 / 21 / 19 |

Tests:

- `src/compiler_rust/driver/tests/interpreter_use_lazy_tests.rs`: 16 tests (6 added by the review fix: init error at first use, top-level statements, same error at every use including a second entry for the same module, worker first use, importer-scoped fallback, shared eager dependency initialized once).
- `pipeline::module_loader::tests::use_lazy_target_is_not_parsed_on_the_interpreter_lane`.
- `test/01_unit/compiler/95.interp/use_lazy_first_use_spec.spl` (SSpec), with
  fixtures in `test/fixtures/compiler/use_lazy/`. 7 examples after the review fix (7/7 on `-lazy2`, 5/7 on `-lazy`); it passed 5/5 on the fixed
  seed and 2/5 on the base seed.

## Review fix (2026-11-30)

An Opus review blocked the first version. Fixed in the seed:

- **Failed loads.** Each lazy entry has a state: Pending, Loading, Loaded or
  Failed(error). A failed load keeps its error. Every later use of a name it
  binds returns that same error, including a failed glob, whose names were
  registered before its init failed. A second importer of the same module
  path also gets the stored error (`FAILED_MODULES`), so the half-finished
  init never runs again.
- **Top-level code.** A first-use load runs under `LazyInitGuard`. While the
  guard is set, the per-module evaluator executes top-level statements
  (`print`, `if`, loops) and propagates `val`/assignment initializer errors,
  as the eager flattened lane does. Nested eager loads inside the lazy load
  get the same treatment. A module shared with an eager importer still runs
  its init once (`p_shared`: one `S INIT RAN`).
- **Workers.** `InterpreterThreadState` now carries a copy of the lazy
  table. The worker runs the closure body under `ClosureOriginGuard`, so the
  closure's module owns the lookup. Before this, the copied
  `CURRENT_EXEC_MODULE` named `std.concurrent.thread`.
- **Scope.** Both triggers start from the executing importer. An unknown name
  forces only that importer's own globs and namespace imports, plus another
  module's NAMED import of exactly that name (eager visibility).

Probes, interpreter lane, base seed `-20261129-lazy.exe` against fixed seed
`-20261129-lazy2.exe`:

| probe | base | fixed |
|---|---|---|
| `use lazy lm_broken.{bf}`, then `bf()` (init `BX = undefined_thing_zz()`) | `a=1` (error swallowed) | `function undefined_thing_zz not found` |
| `use lazy lm_broken.{bf, BX}`, then `BX` | `variable BX not found` | init error |
| spec: second use of a parse-bad / missing / init-failed module | `pb not found` | same error as the first use (named and glob forms) |
| `use lazy lm_glob.*` whose module has a top-level `print` | print never runs | `start`, init line, `g=7` |
| typo in the entry while another module has a pending glob | n/a | not found, and the glob does not load |
| first use on an isolated worker | `function lf not found` | `worker=23` |
| cycle `a -> b -> a` | 111 | 111 |

Peak working set / peak commit, same session, fixture as above:

| seed | no import | `use` | `use lazy` (unused) |
|---|---|---|---|
| base | 16.8 MB / 45.3 MB | 192.5 MB / 230.2 MB | 16.6-16.9 MB / 45.3 MB |
| fixed | 18.5 MB / 45.4 MB | 192.5 MB / 230.2 MB | 17.5-18.0 MB / 45.5 MB |

Location gap fixed in the second review round: the strict top-level loop now
sets each item's span, so the error reads `lm_broken.spl:3:5`, like eager.

## Native-build closure (2026-12-03, `work/seed-use-lazy-deferred`)

`native_project/discovery.rs::extract_reachable_module_paths` (the native-build
reachable-file closure) treated every `UseStmt` as an edge, so a nameless
`use lazy M` still pulled M. It now skips `is_lazy` imports whose target is not
a `Group` (`M`, `M.*`, `M as a`), exactly the pure-Simple contract in
`driver_entry_closure_core.spl`; named `use lazy M.{a, b}` stays a static edge.
Test: `cfg_use_discovery_tests::nameless_use_lazy_adds_no_closure_edge_but_named_does`
(`cargo test --release -p simple-compiler --lib nameless_use_lazy`).

## Still open

- **JIT (default) lane: deferral of unnamed imports (2026-12-03,
  `work/use-lazy-jit-lane-20261203`).** The 2026-12-02 audit stands for
  *runtime* deferral: the JIT is single-shot static-link with no first-use
  hook. What the JIT lane does now, at the flattener's defer site:
  1. `run_file_jit_inner` loads with
     `load_module_with_imports_deferring_unnamed_lazy`. A `use lazy` whose
     importer's text names a name it brings in outside its `use` lines (an
     imported name, the source name behind an alias, or a group's module
     name; any word match, comment and string included; a glob always counts)
     is loaded in place, so the AST, order and cost are those of the eager
     load. One its importer never names is left unloaded; its names and the
     `use` itself are logged, nested modules included (a nested bare
     `UseStmt` does not survive flattening). Its top-level initializers do
     not run, matching the interpreter lane (base JIT printed a deferred
     module's `val` initializer; the interpreter never did).
  2. After the load -- only when the deferral can stand (a `main`, prune
     on) -- the part of each logged import's tree that the closure does not
     hold is read as text, never parsed
     (`DeferredLazyLoad::deferred_names` -> `scan_deferred_lazy_trees`;
     comma imports and the package siblings a lazy `__init__.spl` pulls in
     are followed as the eager load does; a deprecated `std.ffi` path is not
     resolved, since resolving it prints and may exit). Its column-0 declared
     names join the log, and so do the method names of every `impl`, trait
     impl or `extend` of a type its module does not declare, with the
     default methods of a trait its module declares (Fable re-review:
     `Pt.twice` from `trait Sized2` was missed). The guard assumes such a
     method is reached only by its bare name; the JIT prune itself keeps
     every trait-impl method (Fable review of #13923: an impl-only module
     returned `Function 'Pt.dbl' not found`; forcing the eager load on every
     foreign impl instead was measured and rejected: the unused probe's tree
     has `impl AbstractChar for char` in
     `src/lib/common/encoding/external_text.spl`, and it went back to
     234-240 MB / 2.7-4.2 s CPU). The closure is reloaded eagerly when the
     tree has a function body (not an `extern fn`) named like a
     `RUNTIME_FUNCS` entry: codegen-emitted calls bind to it (measured: an
     eagerly imported, never-named `fn rt_string_concat` body made
     `"ab" + "cd"` return its value). The other roots of
     `ast_reachability::is_root` show no effect on the JIT lane and are
     skipped (Fable re-review asked to mirror all of them): measured on an
     eagerly imported, never-named module, neither a decorator body
     (`@my_hook`) nor an `@init` / `@constructor` / `@export` / `@entry` /
     `__module_init*` function runs; mirroring them would also force the
     unused probe eager (`@noalloc fn fnv1a_hash_bytes` in
     `src/lib/nogc_async_mut_noalloc/hash/mod.spl`). It is also reloaded for a
     foreign impl of a trait
     its module does not declare or with a method the runtime calls by
     convention (`__*`, `IMPLICIT_METHODS`; allowed for a module-declared
     trait on a builtin type -- primitive, `Option`, `Result`, array, tuple
     -- e.g. `impl Hash for text` in `src/lib/nogc_sync_mut/src/hash.spl`), a
     decorated method or non-method member (in a trait: a decorated
     method), an inline `mod x:` body, a `literal fn`, a global initializer
     (`val` / `let` / `export` / ... or a bare `NAME = value`, continuation
     lines included) that is not only literals (numbers, plain strings,
     `true` / `false` / `None` / `nil`, a unary minus, list / tuple / dict
     brackets, earlier literal globals, and `T(...)` of a struct or class of
     the same module with no `new` / `__init__` / `init` / `constructor`
     member or decorator, whose arguments are these or the module's
     function names -- needed by
     `src/lib/nogc_sync_mut/io/group_process_owner.spl:32`: an allowlist, since Fable round 4
     found `export G = side()`, `G = Holder.make` and `G = 3 |> sidep`
     past the earlier call-shape check), a column-0 line the scan does not
     recognise, an unreadable file, `use` lines that do not parse, or a
     `std.ffi` path. Any other top-level statement (a call, `print`, a
     compound assignment) is skipped: measured on an eagerly imported,
     never-named module, `side()` and `G += side()` do not run on the JIT
     lane, but `G = side()` (and `G = [` / `side(),` / `]`) does, like a
     `val` (Fable round 3: the bare form was first classed as a statement). If
     the scan-forced reload fails (a deferred module that does not parse),
     the deferred closure is kept, so an unused broken `use lazy` does not
     fail the run (Fable re-review: `this is not ( valid simple` demoted the
     JIT). Each case is pinned by
     `module_loader::tests::lazy_tree_scan_flags_unnamed_effects`.
  3. Guard, in the AST prune that already runs
     (`mir::retain_reachable_ast_functions_naming`, one scan): if a kept item
     other than a `use` statement names a logged name (another module calls
     it, an alias's source name, or an unlisted sibling, without importing
     it), or there is no `main`, or `SIMPLE_JIT_AST_PRUNE=0`, the closure is
     reloaded with `load_module_with_imports_reusing_parses`.
     That is the plain eager load, except that a module the first pass parsed
     takes its parse from the cross-lane cache (no second parse, no repeated
     parser hints).
  4. Otherwise the entry's bare `use lazy` statements are dropped before HIR
     (pass 0.5b would parse their targets).
  Remaining limits:
  - An import its importer names is loaded at startup even when only an
    unreachable function or a never-taken branch uses it (a runtime-gated
    policy call is such a case). It stays zero-cost there only on interpreted
    lanes. A reachability-based variant that also deferred names used only in
    functions `main` cannot reach was measured and rejected: it reloads the
    closure whenever the import is needed, +16% CPU on a large closure.
  - HIR import loading still reads a NESTED module's lazy target for signature
    types (best effort, failures ignored, as before). It is not flattened,
    lowered or compiled.
  Evidence (Windows, `SIMPLE_EXECUTION_MODE=jit`, peak working set / CPU,
  3 runs each, base = seed built from `48c233b9502`, new = this branch;
  `measure.ps1`):

  | probe | base | new |
  |---|---|---|
  | no import | 14.0-17.4 MB / 62-125 ms | 17.9-20.2 MB / 62-94 ms |
  | `test/fixtures/compiler/use_lazy/jit_unused_lazy_probe.spl` | 233-243 MB / 2.05-2.11 s | **18-21 MB / 94-109 ms** |
  | `.../jit_nested_lazy_probe.spl` (rc 5) | 234-236 MB / 2.11-2.20 s | **70-84 MB / 0.61-0.64 s** |
  | eager `use` of the same module | 232-244 MB / 2.06-2.20 s | 232-244 MB / 2.06-2.14 s |
  | lazy, named in a never-taken branch | 232-244 MB / 1.95-2.16 s | 232-242 MB / 2.05-2.14 s |
  | large eager closure + named small lazy | 232-242 MB / 2.05-2.14 s | 232 MB / 2.06-2.11 s |
  | large eager closure + unnamed small lazy | 232-244 MB / 2.08-2.14 s | 232-242 MB / 2.02-2.19 s |

  Re-measured 2026-12-04 after the Fable re-review fixes, seed
  `simple-local-20261203-lazyjitfix.exe` (new) vs `...-lazyjit.exe` (base,
  #13923), 3 interleaved rounds on a loaded host (peak RSS / CPU):

  | probe | base | new |
  |---|---|---|
  | `jit_unused_lazy_probe.spl` | 13.9-17.2 MB / 16-109 ms | 22.4-28.8 MB / 281-406 ms |
  | `jit_nested_lazy_probe.spl` (rc 5) | 82.4-84.1 MB / 0.50-0.75 s | 84.4-89.9 MB / 0.73-0.80 s |
  | eager `use` of the same module | 231.7-245.6 MB / 2.03-2.28 s | 232.5-235.5 MB / 2.20-2.30 s |
  | `p7_mir_off.spl` | 1367-1370 MB / 34.1-35.8 s | 1367-1371 MB / 35.5-37.1 s |

  `mir_hash=483848787` on all six p7 runs. Both lazy probes stay deferred
  (`ast-reachability ... (use lazy deferred)`). Per phase
  (`SIMPLE_RUN_PHASE_TRACE=1`, unused probe, warm): the deferring load
  23-115 ms, as before; the tree scan (`use_lazy_tree_scan`) 231-265 ms. A
  temporary instrumented build split one warm scan (before the two cuts
  below) as: 148 files, 419 `canonicalize` calls 23-26 ms, import
  resolution (`lazy_use_target_files`) 162-185 ms, reading and the line
  scan ~80 ms, parsing the `use` lines 14-17 ms. Cuts: duplicate spellings
  skip `canonicalize`, and imports resolve under the resolve-use memo
  (290 -> 231-265 ms); the scan does not run without a `main` or with the
  prune off; it reads through the module source cache (a later reload
  reuses the text), and package siblings are memoised. The remaining
  +~0.2 s CPU / +6-12 MB is the price of reading the 148-file tree the
  deferral skips; it is dominated by import resolution.

  Round 3 (2026-12-04, seed `simple-local-20261203-lazyjitfix.exe`). Import
  resolution re-probed the same `std.*` path from every importing
  directory: the resolve-use memo is keyed on the importer's directory, and
  each importer's ancestor climb reaches the same stdlib roots.
  `resolve_from_stdlib_root` is now memoised per `(root, parts)` for the
  scan scope (the answer does not depend on the import target), and the
  numbered-layer walk no longer clones each directory listing. Same three
  interleaved rounds, CPU / peak RSS (base = #13923 seed; the round-3 build
  before the last key change):

  | probe | base | round 3 |
  |---|---|---|
  | `jit_unused_lazy_probe.spl` | 62-125 ms / 15.7-21.9 MB | 219-359 ms / 21.4-26.4 MB |
  | `jit_nested_lazy_probe.spl` (rc 5) | 625-734 ms / 79-82 MB | 719-859 ms / 88-91 MB |
  | eager `use` of the same module | 2.03-2.33 s / 241-247 MB | 2.22-2.53 s / 233-244 MB |
  | `p7_mir_off.spl` | 36.7-40.9 s / 1367-1372 MB | 36.6-38.7 s / 1368-1370 MB |

  `mir_hash=483848787` on all six p7 runs. Wall-clock phases were unusable
  that day (other phases of the same runs swing 0.5-11 s), so the scan now
  reports its own breakdown under `SIMPLE_NATIVE_BUILD_RUST_TRACE=1`
  (`[rust-jit] use lazy scan ...`). Unused probe, 5 warm runs (the total range also covers the 3 rounds of
  the round-5 build):

  | part of the scan | value |
  |---|---|
  | files scanned | 148 |
  | total (best case, warm) | 193-286 ms |
  | import resolution (419 `resolve_use_to_path` calls) | 132-153 ms |
  | `canonicalize` | 7-17 ms |
  | reading, the line scan and `use` parsing | 46-104 ms |
  | stdlib-root calls / answered by the new memo | 1524 / 725 (48%) |
  | first-time path probes (`fs_probe` cache misses) | 10093 |

  These are best-case figures (warm cache, lightly loaded host); the round-4
  reviewer measured the same scan at 341-1696 ms on a loaded host. The memo
  halves the stdlib-root calls, but the time is in the ~10k
  first-time path probes needed to resolve the tree's distinct imports
  (~14 us each), which the eager load pays too; repeated probes were already
  free (`fs_probe` caches every path). So the unused probe stays ~+0.15-0.25
  s CPU above #13923, and only a cross-run summary removes it: todo 915.

  **Scan mode switch (2026-12-06, beta seed
  `C:/dev/keep/seeds/simple-local-20261205-lazyjit-beta.exe`, rev
  `0cc5f77e390`).** `SIMPLE_LAZY_SCAN` is read once per process:
  - `full` (the default) runs the whole tree scan and keeps every guarantee
    above.
  - `fast` is an opt-in for speed. It skips the scan and guards only the
    names the `use lazy` lines bind, as #13923 did. It drops every check
    that needs the scan: a foreign `impl` or trait default method reached by
    method name, a root or runtime-named function, a global initializer that
    runs code, a `T(...)` whose type has a construction hook or a field
    default that runs code, a `literal fn`, an inline `mod` body, text the
    scan cannot read, and the tree's other top-level names. An unused lazy
    module with any of these stays deferred, and its load-time effects do not
    run.
  - Any other value prints a warning and means `full`.

  The scan now also follows an open `(`, `[` or `{` across lines, whatever
  the column, so a column-0 continuation of a global or of a field default is
  checked as part of the value. A class-level `static val` is not evaluated at
  load on the JIT (measured), so it is not an effect.

  Unused probe, 3 interleaved rounds:

  | seed | CPU | peak memory | scan total |
  |---|---|---|---|
  | #13923 | 47-156 ms | 16.9-18.5 MB | no scan |
  | beta, `fast` | 31-62 ms | 19.2-21.5 MB (one run exited before it was sampled) | skipped |
  | beta, `full` | 141-297 ms | 22.2-27.0 MB | 256-335 ms |

  Every beta run: `(use lazy deferred)`; every `full` run: `complete=true`.
  `fast` matches #13923. `full` still resolves 419 imports (799 stdlib-root
  misses, 10096 first-time path probes); a group or glob import is now
  memoised on its path alone (stdlib-root calls 1524 -> 1066), and the scan
  no longer keeps the text of files it only read. That cost is the price of
  the guarantees; a cross-run scan cache (todo 915) is what would remove it.

  **Known limit: the eager reload is all or nothing (round 7).** When the
  scan finds a file that needs the eager load, the whole closure is reloaded.
  If a different unused lazy module in that closure does not parse, the
  reload fails, the deferred closure is kept, and the effect the first file
  needed does not run. Round 8: the scan collects every cause. On a failed
  reload it drops the causes in the file that failed; if any remain, an
  always-on warning names all of them (`path:line`) and the reload error,
  otherwise the failure goes to the trace only. A file with a bracket still
  open at the end is read as broken and unused, not as a cause, so a plain
  unused broken module prints nothing. Reloading only the imports that need
  it is todo 916. The scan also follows `export * from m` and
  `export {A, B} from m` re-exports now; before, it skipped them.

  The nested probe keeps ~50-65 MB over no import: HIR reading the lazy
  target for signature types. `SIMPLE_NATIVE_BUILD_RUST_TRACE=1` counts are
  identical to base when the import is loaded in place (8577 items / 7466
  kept / 2320 lowered / 110 reachable) and drop only the small module's items
  when it is deferred. The interpreter-lane guard `p7_mir_off.spl` is
  unchanged: `mir_hash=483848787` on all 6 runs, CPU 34.5-35.7 s base vs
  35.3-37.2 s new. Tests: `driver/tests/jit_use_lazy_tests.rs` (5; the two
  deferral tests fail on base with `module load error: parse ...
  lazy_broken.spl`), `pipeline::module_loader` (3 new) and
  `mir::ast_reachability::naming_counts_only_kept_items`;
  `interpreter_use_lazy_tests.rs` 24/24 unchanged.
- **Trigger limits.**
  - A frame-local definition with the same name wins.
  - The hooks cover calls, identifier reads, method receivers and assignment
    targets. Pattern positions are not hooked.
  - Inside a context-object block, the miss-triggered fallback runs after
    `CONTEXT_OBJECT` dispatch. A name pending only for ANOTHER module is
    therefore not forced there; the binding-first trigger still runs first.
  - A method found only through an impl block of the lazy module needs an
    instance, and an instance can only come from a constructor, which does
    trigger the load.
  - A pending `use lazy m.*` is forced by any unresolved name used IN ITS
    OWN importer (not by other modules), so prefer named groups when zero
    cost matters.
- **Fallback scope (second review round).** The first round made the miss
  fallback strictly per importer, which broke bare calls after a namespace
  import (`src/lib/nogc_async_mut/mcp/main_lazy.spl` does
  `use lazy std...main_lazy_diag_tools`, then calls its functions by bare name)
  and changed `cross.spl` (`lf()` via `x.spl`'s `use lazy lm_helper.{lf}`) from
  `r=20` to not-found. Owner direction: match eager visibility until eager is
  fixed. A miss now forces the importer's own named imports, then its own
  namespace and glob imports, then another module's named import of exactly
  that name. Another module's globs and namespaces are never forced, so a typo
  still cannot initialize them.
- **Failure scope (second review round).** Failures are recorded per module
  by the evaluator (its own evaluation only), so an eager dependency of a lazy
  module that fails is refused on its next load too, and a failing dependency
  import fails the dependent module under a lazy load. An importer's use-list
  error (private or unprovided name) is no longer stored: the loader caches
  the module before those checks run.
- **Workers.** An isolated worker loads into its own copy of the caches, so a
  module first used on N workers runs its top-level side effects N times.
- Test harness: running a second entry through `Runner::run_file_interpreted`
  on the same thread fails with "Cannot resolve module: X" when module `X` was
  written to disk AFTER the first run. The driver tests write every module
  first. This looks like a per-thread resolution cache. It is not caused by
  `use lazy`, but it was not checked on base.
- Two groups of existing `simple-compiler` lib tests fail in this worktree:
  - `module_tests`: 6 in-memory tests fail with "Cannot resolve module: core".
    Not checked on base.
  - `interpreter_module::module_loader::tests::loads_real_exports_from_nogc_sync_mut_io_package`.
    It fails on base too, so it predates this change.

## Follow-up (2026-12-30): initializer calls of a deferred module

A module loaded at first use ran its global initializers with a function table
of only its own functions and the names it imports. An imported function called
there could not reach the helpers of its own module:

```
# cat_a.spl: pub fn build_a calls the private fn _hidden_a
# svc_a.spl: use cat_a.{build_a}  +  var SVC_VALUE: i64 = build_a(41)
# main.spl:  use lazy svc_a.{svc_value}   -> function `_hidden_a` not found
```

`use lazy` reported the error; a `use` inside a function swallowed it and left
the global unbound. `process_imports_and_assignments` now passes the global
function table, as the eager lane does. Tests:
`deferred_module_initializer_*` in `driver/tests/interpreter_use_lazy_tests.rs`.

Second fault behind the first: such an initializer calling a static of a
separate `impl` block (`SessionBlockCatalog.empty(1)`) got "unknown static
method" when the entry imports the struct too. The owner table then holds the
definition from before the `impl`, and the impl table passed to the initializer
is empty. `handle_constructor_methods` now falls back to `GLOBAL_IMPL_METHODS`,
as the instance-method dispatch does.
