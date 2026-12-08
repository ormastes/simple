# Seed interpreter: a later glob import evicts a selective import; `T?` -> `T` call args unchecked on run/test

Date: 2026-12-08
Status: PART 1 FIXED in the Rust seed (branch
`work/seed-glob-import-20261208`; needs a seed redeploy to take effect on
`bin/local/simple`). PART 2 is still OPEN: the run/test half is in the Rust
seed and nothing landed there; the self-hosted compile half has a
**warning-level** stage 1 (E-OPTION-ARG, 2026-12-08, see "Stage 1 landed"
below); it is not a hard error yet because the cross-module fallout could not
be measured on this host.
Found by: follow-up to PR #15370 (`compiler.common.config.env_get` collision).
Same-lane code fix: branch `work/env-get-collisions-20261208` removed the three
remaining `env_get -> text?` collisions. That PR fixes instances only, not
either mechanism below.
Seed measured: `bin/local/simple`, sha256 prefix `c51f041049ac5486`.

## Summary

#15370 described its crash as "the interpreter resolved whichever module
loaded first". Two separate gaps are involved:

1. **Name resolution, the mechanism reproduced for #15370's first case.**
   `driver_types.spl` had `use std.env.{env_get}` and
   `use compiler.common.config.*`. In a NON-entry module on the seed tree-walk
   interpreter, a glob import (`use m.*`) that comes after a selective import
   (`use n.{f}`) and also exports `f` replaces the selective binding. The rule
   is statement order within the importing module: the last `use` wins. The
   HIR/JIT lane disagrees, because there an explicit import always beats a
   glob.
   **Unexplained:** #15370 also reported that `driver_config_layout_spec`
   still failed after the glob in `driver_types.spl` was replaced by an
   explicit list. Spec-level import order was the only difference. The
   simple probes do not reproduce that. A glob in the ENTRY file before or
   after the selective-importing module printed `TEXT_FORM` both ways (table
   below). A second, transitive mechanism may exist, for example another
   module that glob-re-exports `compiler.common.config`. It was not isolated.
2. **Type checking.** A value of type `text?` passed to a `text` parameter
   gets no blocking check on any executing lane:
   - On seed `run`/`test` there is no general argument type check at all; an
     `i64` passed to a `text` parameter is accepted too.
   - On the self-hosted compile lane the pure-Simple unifier does produce the
     mismatch, but the default severity is Advisory, which drops it.
   - `simple check` reports it as E1003.

Note: closing gap 2 alone would **not** have caught #15370. HIR lowering
resolves the selective import correctly, so a static argument check sees a
`text` value and passes. The `None` only appears after the interpreter
rebinds the name at runtime.

## 1. A glob import evicts an earlier selective import (seed interpreter)

### Reproduction (deleted probe files, reproduced inline)

```
# mod_text.spl     pub fn probe_get(key: text) -> text: ""
# mod_opt_pub.spl  pub fn probe_get(key: text) -> text?: nil
# mid.spl
use test.tmp_probe.mod_text.{probe_get}
use test.tmp_probe.mod_opt_pub.*
pub fn mid_value() -> text:
    val v = probe_get("k")
    if v == "": return "TEXT_FORM"
    "OPTION_FORM"
# entry: use test.tmp_probe.mid.{mid_value}; print mid_value()
```

| lane | `mid.spl` order | result |
|---|---|---|
| JIT (default `run`) | selective, then glob | `TEXT_FORM` (correct) |
| `SIMPLE_EXECUTION_MODE=interpreter` | selective, then glob | **`OPTION_FORM`** (wrong) |
| `SIMPLE_EXECUTION_MODE=interpreter` | glob, then selective | `TEXT_FORM` |
| interpreter, ENTRY file instead of `mid.spl` | either order | `TEXT_FORM` |
| interpreter, `mid.spl` selective only, entry has `use mod_opt_pub.*` | glob before or after `use mid` | `TEXT_FORM` |

Binding trace (`SIMPLE_DEBUG_DUPDISPATCH=1`, interpreter, row 2) shows the
eviction directly. The selective binding is recorded, then the glob layer is
pushed over it, and the call returns `OPTION_FORM`:

```
[bind] importer=.../midg.spl local=probe_get -> (.../mod_text.spl, probe_get)
[bind-layer] importer=.../midg.spl source=.../mod_opt_pub.spl
OPTION_FORM
```

Two glob imports that both export the name, with no selective import: the
HIR lane raises the hard error `ambiguous call to 'probe_get': 2 co-compiled
definitions` (`src/compiler_rust/compiler/src/hir/lower/lowerer.rs:1692`).
`exec_core.rs:1132` then demotes the module to the interpreter, which
flat-picks a definition and crashes with
`method 'to_lower' not found on type 'enum' (receiver value: Option::None)`.
The 2026-11-11 addendum of
`jit_co_compiled_definition_ambiguity_debt_2026-09-15.md` already records
this as residual 1.

### Cause

`src/compiler_rust/compiler/src/value.rs:836` `ModuleBindings::push_layer`
handles a glob import. It evicts every `forward` (explicit) binding whose
name the glob layer also exports ("Equivalent to `insert`ing each name in
turn"), so the later glob wins. The caller is
`interpreter_module/module_evaluator/evaluation_helpers.rs:999`
(`ImportTarget::Glob => record_import_layer(...)`). Selective imports are
recorded at `:1003-1021` through `record_import_binding`, but an unaliased
selective import gets no env entry of its own, so only the binding table
protects it, and `push_layer` removes it from that table. The lookup at
`value.rs` `ModuleBindings::get` would already prefer `forward` over layers
if the entry still existed.

### Fix (2026-12-08, branch `work/seed-glob-import-20261208`)

Scope: callables resolved through the binding table (the Priority-4
overload / import-bound call path), which is where both cases surfaced.

- `value.rs` `ModuleBindings` now tracks which `forward` entries came from a
  glob expanded name by name (`from_glob`). `push_layer` evicts only those;
  an EXPLICIT entry (selective import, alias, selective re-export) is kept,
  and `insert_from_glob` never replaces one. `get` already preferred
  `forward` over layers, so an explicit import now wins in either `use`
  order. The flattened-marker glob expansion
  (`interpreter_eval.rs` `record_resolved_import_binding`, local `*`) records
  through the new `record_owner_glob_binding`.
- `interpreter_call/mod.rs` `import_bound_candidate`: when the caller does not
  define the name and no `forward` entry answers it, the new
  `ModuleBindings::layer_bindings` lists every distinct binding the glob
  layers offer. Each is walked through re-export facades
  (`walk_import_binding_to_declaration`, the former inline loop) to its
  DECLARING (owner, name); invisible declarations are dropped and public ones
  preferred, as in `flatten_glob_declarers`. Two or more distinct
  declarations are the error `ambiguous call to `name`: N glob imports of
  `<module>` provide it ...` (same `[compiler_cross_module_private_symbol_collision]`
  tag as `lowerer.rs`). Exactly one is used directly.
- Same-signature duplicates: measured on the old seed, the JIT lane ALSO
  refuses two same-signature glob sources (`ambiguous call to gip_probe`,
  then demotes). The interpreter now matches it and errors too, so the
  "same-signature keeps the warning" line of the proposal below was not
  followed. The co-compiled-definition WARNING is unchanged.

Evidence (old seed `c51f041049ac5486`, new seed built from the branch
`a89e5739d544dab2`, `build/cargo-target/release/simple`):

- `test/01_unit/compiler/95.interp/glob_import_explicit_precedence_spec.spl`
  (fixtures `test/fixtures/compiler/glob_import_precedence/`, binary from
  `SIMPLE_BIN`): old seed 3/8 pass (selective-then-glob printed
  `OTHER_FORM`; two globs printed `OTHER_FORM` rc=0 on interpreter and after
  JIT demotion), new seed 8/8.
- Rust: `value_tests_glob_precedence.rs` (4 tests) beside the existing
  `value_tests_foreign_thread_bindings.rs`.
- No change on either binary for `env_get_option_collision_spec`,
  `driver_config_layout_spec`, `same_name_fn_binding_spec`,
  `local_fn_shadows_spec_dsl_spec`, `spec_wrapper_dsl_gate_spec`,
  `ambiguous_co_compiled_call_compile_error_spec`,
  `ambiguous_co_compiled_fn_call_error_spec`, `import_warning_spec`,
  `jit_module_namespace_import_spec`, `use_lazy_first_use_spec`,
  `dbd_implicit_self_read_and_imported_static_call_spec`, and six multi-glob
  `test/01_unit/lib` specs under `SIMPLE_EXECUTION_MODE=interpreter`
  (pre-existing failures in `same_name_fn_binding`, `spec_wrapper_dsl_gate`,
  `import_warning`, `rt_hal_exact_type_id` are identical on both).

JIT parity, measured per shape (old seed / new seed, `jit` vs `interpreter`):

| shape (in a non-entry module unless noted) | JIT (both seeds) | old interp | new interp |
|---|---|---|---|
| selective then glob | `TEXT_FORM` | `OTHER_FORM` | `TEXT_FORM` |
| two globs, different signatures | ambiguous, demotes | `OTHER_FORM` | ambiguous error |
| two globs, same signature | ambiguous, demotes | picks one | ambiguous error |
| two globs splitting an overload set (`f(i64)` / `f(text)`) | ambiguous, demotes | scored by args | ambiguous error |
| glob of a module that only IMPORTS `f` + glob of a declarer | ambiguous, demotes | declarer's `f` | ambiguous error |
| ENTRY file with two globs | ambiguous, demotes | first glob's `f` | first glob's `f` (unchanged) |

Residual: the ENTRY module records globs through `interpreter_eval.rs`
(`ImportTarget::Glob` copies each export into `functions`/env and records only
the latest `*` edge, no binding layers), so the two-glob check never sees
both sources there. Entry files (every spec) still pick a definition instead
of erroring after JIT demotion. Not changed here: spec files carry many globs,
and widening the hard error to them needs its own false-positive census.

Not covered: module GLOBAL values (non-callables) resolve through the env
layers, not the binding table; that path was not exercised. The #15370
"transitive" residual above was
not reproduced and is not addressed.

### Original proposal (superseded by the fix above)

- In `push_layer`, do not evict `forward` entries recorded by a selective
  import. Keep a per-entry `explicit` flag, or keep a set of explicit names.
  This makes explicit imports beat globs in either order, as on the HIR lane
  (`flatten_owned_callable` rules 2 and 3).
- Two glob layers that both export a name with **different signatures**
  should then be an error on the interpreter lane too, matching
  `lowerer.rs:1692` (owner decision 2026-11-09). Same-signature duplicates
  keep the current warning.
- Spec: run the `mid.spl` fixture above under
  `SIMPLE_EXECUTION_MODE=interpreter`. It must print `TEXT_FORM` for both
  import orders.
- Check this against the parallel open bug
  `seed_overload_owner_flattened_param_order_dependent_rejection_2026-12-06.md`,
  which touches the same binding-layer code.

## 2. `T?` -> `T` call arguments are not checked on run/test

### Evidence (seed `c51f041049ac5486`)

| probe | `simple run` (JIT) | `simple check` |
|---|---|---|
| `val v: text? = nil; takes_text(v)` | runs; `raw.to_lower()` on nil prints an empty line | `error[E1003]: type mismatch: expected text, found text?` |
| `val n: i64 = 5; takes_text(n)` | runs; prints `<value:0x5>` | `error[E1003]: ... expected text, found i64` |
| `val v = probe_get("k")` (`-> text?`); `takes_text(v)` | runs; prints an empty line | (not reached; see below) |

The lanes also disagree at runtime: the JIT silently treats `None` as empty
text, while the interpreter raises `method not found on Option::None`.

### Where the check lives

- **Pure-Simple checker (correct).**
  `src/compiler/30.types/type_infer/core.spl:174` unifies `Optional` only
  with `Optional`. `T?` against `T` falls to the mismatch arm at `:289`, which
  `src/compiler/90.tools/lint/check_diagnostic.spl:33` renders as E1003. This
  runs only in `simple check` (`src/compiler/90.tools/lint/semantic_check.spl:111`).
  Its spans are `0:0` (the found text appeared at `p_F.spl:0:0`), which is a
  minor separate defect.
- **Self-hosted compile lane (pure Simple).** The same inference runs during
  compilation in `src/compiler/80.driver/hir_typecheck_consumer_v1.spl:106`
  (`collect_module_typecheck_receipt_v1`), so a mismatch is produced. Whether
  it blocks depends on `TypecheckPassSeverity`:
  - Under `Advisory` it is dropped (`:155-165`).
  - `driver_typecheck_severity.spl:72-82` resolves an unknown or empty
    profile to `Advisory`, and so do `strict` and `moderate`.
  - Only `robust` (Warn) and `critical`/`verified` (Deny) surface it.
  - `option_shape_severity_verdict_v1` (`:34`) promotes only Option *method /
    pattern / unguarded-assign* shapes to `MandatoryError`. A plain
    `T?` -> `T` argument mismatch is not on that list.

  So on this lane the mismatch is caught and then dropped. A pure-Simple stage
  would add a classified Option-into-scalar argument mismatch to the
  `MandatoryError` list. Like the seed fix, it first needs a census:
  run at `robust`, which is Warn, and collect the output.
- **Seed HIR lowering (the run/test lanes), which has the gap.**
  `src/compiler_rust/compiler/src/hir/lower/module_lowering/function.rs`:
  - The return side already rejects `T?` into a scalar `T`:
    `validate_declared_return_type` (`:765`) uses `is_option_into_scalar` (`:721`) and
    emits E1003 (`:773`). It runs before `hir_types_compatible`, because that
    function admits `T?` as `T` (both share the pointer representation).
  - At call arguments, `reject_float_for_int_slot` (`:498`, 6 call sites)
    rejects only float -> int and `[u8]` element mismatches. It has no
    `is_option_into_scalar` arm. Everything else goes through
    `hir_types_compatible`, which accepts `T?` for `T`.

The narrow fix is to add
`if self.is_option_into_scalar(expected, value.ty) { Err(E1003 ...) }` to
`reject_float_for_int_slot`. This was **not implemented**: it is Rust seed
code, and red/green cannot be shown without rebuilding and redeploying the
shared seed.

### Fallout count (static lower bound, heuristic)

A scratch grep heuristic (not committed) looked for two patterns: a call to
an Option-scalar-returning fn passed directly as an argument, and a local
bound from such a call and later passed to a parameter declared with the bare
scalar type. It covered 764 Option-scalar fns in `src/` and found **9
candidate sites**. None of them is a live bug:

- 5 are false positives of the heuristic: the `?? ""` sits on a continuation
  line (`package_module_index.spl:796`, `scv/compile_source_inventory.spl:150,1183,1364`),
  or `.unwrap()` is applied (`80.driver/processing_query_expansion.spl:892`).
- **4 are correct code that is presence-guarded** before the call:
  - `http_server/worker_owner.spl:518` after `if range_hdr.?:`
  - `os/drivers/gpu/board_vulkan/boundary_enumeration_provider.spl:243,278,279`
    after `if not x.?: return nil`

The heuristic cannot see sites typed through inference: method returns,
`dict.get`, generics, or fields. **The real fallout is therefore unknown.**
The deciding risk is flow narrowing. If seed lowering does not narrow a local
after an `x.?` guard, a non-narrowing argument check rejects correct code like
the 4 guarded sites above. Whether the return-side `is_option_into_scalar`
check narrows was not verified.

### Proposed staged plan

1. **Measure.** Add the call-argument `is_option_into_scalar` arm behind
   `SIMPLE_OPTION_ARG_CHECK=warn`. In this mode it prints the E1003 text and
   continues. Rebuild the seed into a private `CARGO_TARGET_DIR` and run the
   unit tree once to collect the census. Record sites and the per-reason
   split (unguarded vs guarded-but-not-narrowed).
2. **Narrow.** Make the check flow-aware: a local is `T` inside `if x.?:`,
   after `if not x.?: return`, and inside `if val y = x`, mirroring the
   pure-Simple checker. Re-run the census. Only unguarded sites should remain.
3. **Fix the sites.** Use `?? <default>` where empty is the intended meaning,
   or `-> T?` parameters where absence is meaningful. Never widen nil (owner
   rule).
4. **Make it fatal.** Make the arm a collected E1003 (the
   `is_collected_type_error` path in `module_pass.rs:2229`) and delete the
   knob. Red/green spec: the `p_F` probe must fail on `run` with E1003.

### Stage 1 landed: pure-Simple compile path, warning-level (2026-12-08)

Branch `work/option-arg-check-20261208`. No Rust seed change.

- **Classifier.** `infer_function_call`
  (`src/compiler/30.types/type_infer/inference_expr_calls.spl`) renames a
  call-argument mismatch to `E-OPTION-ARG` when the argument's type is `T?`
  and the parameter's top-level type is not optional. The message names the
  callee and the enclosing function, because these diagnostics print at
  `0:0`. The scalar arm (`T?` into `i64`/`f64`/`bool`/`char`) is reported
  by `_subsume_fallback`, and that report on the same argument span is tagged
  too. Only shapes whose absence is certain are classified: an immutable
  local, or a call or method-call result. A `var` local, a field and an index
  are never narrowed, so a guarded use would look unguarded. Those keep the
  plain mismatch at pass severity. A nested mismatch (`[text?]` into `[text]`)
  is not classified.
- **Severity.** `collect_module_typecheck_receipt_v1`
  (`src/compiler/80.driver/hir_typecheck_consumer_v1.spl`) puts E-OPTION-ARG
  in `warnings` under Advisory and Warn, and in `errors` under Deny. Before
  this change it was dropped under Advisory. Under Deny it was already an
  error as a plain mismatch, so Deny behaviour is unchanged.
- **Narrowing fixes** (`src/compiler/35.semantics/narrowing.spl`). Two bugs
  made correct guarded code look unguarded:
  1. `x.?` narrowed only `Var`, but HIR lowering spells a named local as
     `NamedVar`. `is_some()`/`is_none()` already accepted both. `x == nil` /
     `x != nil` deliberately stay `Var`-only and give a `NamedVar` local NO
     narrowing: in compiled Simple `None == nil` is false, so a nil
     comparison is not a presence guard (owner rule: never widen nil).
     `if v == nil: return; f(v)` is therefore still reported (spec case).
  2. `not <presence fact>` negated through `negate_facts`, which drops a
     presence fact. A second negation then had nothing to restore, so
     `if not x.?: return` never narrowed `x` afterwards. `not` now yields the
     "x is nil" fact (`NilCheck(negated: true)`, no narrowing), and negating
     that gives `T`. `negate_facts` itself is unchanged, so else-branches
     still get no fact. Only `x.?` and truthiness facts take this path;
     `not (x != nil)` gives no narrowing.
- **Specs** (red then green, seed `bin/local/simple` running the worktree's
  pure-Simple source):
  - `test/01_unit/compiler/type_infer/option_arg_into_plain_param_receipt_spec.spl`:
    20 examples; 8 red on base, 20/20 green (the `== nil` early-return
    case is reported).
  - `test/01_unit/compiler/semantics/narrowing_spec.spl`: 5 new examples;
    4 red on base, 41/41 green.

**Why it is not a hard error yet (fallout not measured).** A census needs
cross-module callee signatures. `simple check` is per file: on
`src/lib/nogc_async_mut/http_server/worker_owner.spl` it stops at 95
`HIR lowering` errors (`unresolved type: Channel`, ...), and a two-module
probe reports `missing module surface` for every import. It is blind to any
file that imports. The full-closure driver needs a built self-hosted
compiler, and none is deployed here (`typecheck_burndown.md` P0/P1, same
wall). Single-file probes confirm the classifier: the unguarded call reports
1 E-OPTION-ARG, and the guarded `if not v.?: return` form reports 0. The
heuristic grep above (9 candidates, 0 real) is the only source-wide number.

**Not covered:** method-call arguments. `infer_method_call` never checks
arguments against parameter types; it returns a fresh variable. That needs
its own stage.

**Next stage (2a).** On a host with a deployed self-hosted compiler, build
the compiler and a representative app set with the default profile. Collect
every `E-OPTION-ARG` warning, fix the real sites (`?? default` or a `T?`
parameter; never widen nil), then move the class to
`OptionShapeSeverityVerdictV1.MandatoryError` (one line in
`option_shape_severity_verdict_v1`). Spec flip: change "stage 1 is
warning-level: Advisory adds no error" to expect 1.

## Related

- PR #15370: `compiler.common.config.env_get` renamed to
  `_compiler_config_env_get_opt`.
- `jit_co_compiled_definition_ambiguity_debt_2026-09-15.md` (residual 1:
  the interpreter flat-picks after JIT demotion).
- `tierless_std_import_ambiguity_resolves_by_registration_order_2026-07-29.md`.
  `std.env.variables` exists under several tiers. Before this lane, the
  gc-tier copy defined the Option form.
