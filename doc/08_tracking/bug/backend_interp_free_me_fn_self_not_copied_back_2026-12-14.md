# Self-hosted backend interpreter silently drops `self` mutation in a free `me` function

- **Severity:** P2 (silent lost write: no error, no warning)
- **Found:** 2026-12-14, Fable review of lane sub4-s2-me-topup
- **Component:** `src/compiler/10.frontend/_FlatAstBridge/convert_nodes.spl` `convert_decl_fn`
  (the interpreter gate in `interpreter_calls.spl` `call_hir_function` was the first suspect)
- **Status:** fixed in source 2026-12-15 (work/free-me-copyback-20261215); open until a rebuilt
  Stage 2 passes the closing gate below

## Reproduction

```simple
struct P:
    x: i64
    xs: [i64]
impl P:
    me set(v: i64):
        self.x = v
    me add(v: i64):
        self.xs.push(v)
        self.x = self.x + 1

struct Loader:
    cfg: P
    mods: Dict<text, P>
    n: i64
impl Loader:
    me begin(k: text, v: i64) -> i64:
        self.n = self.n + 1
        self.cfg.set(v)
        self.cfg.add(v)
        self.mods[k] = P(x: v, xs: [])
        self.n

me loader_begin(self: Loader, v: i64) -> i64:
    self.begin("free", v)

fn main():
    var l = Loader(cfg: P(x: 0, xs: []), mods: {}, n: 0)
    val r4 = loader_begin(l, 8)
    print "G r4={r4} n={l.n} cfgx={l.cfg.x}"
```

| Binary | Output |
|---|---|
| seed `bin/local/simple run` | `G r4=1 n=1 cfgx=9` |
| Stage 2 `stage2_cc866b3` (sha256 `f4b61f556920c7c7`) | `G r4=1 n=0 cfgx=0` (the mutation is lost) |

Probe: `rv1.spl`, section G (the lane scratch directory, not durable).

## Cause

`interpreter_calls.spl:806` publishes the receiver copy-out only when

```simple
if i == 0 and i < n_args and fn_.is_method and not fn_.is_static:
    copy_receiver = interp_copyout_struct_receiver(fn_.is_mutable, param.name, value)
```

A free `me f(self: T, …)` function is `is_mutable` with an explicit `self` param 0, but
it is not `is_method`. Its final `self` is never published, so the caller's value is not
updated. Git blame traces the gate to release commit `915f1d28127`, before this lane.

**Update 2026-12-15: the gate was not the whole cause.** `b2e211abe4e` changed the gate to
`fn_.is_mutable and not fn_.is_static`, and Stage 2 `stage2_relctl_3c5bfd1` (which contains
it) still failed the direct spec. The frontend never set `is_mutable` on a free `me`:

- `core/_ParserDecls/fn_struct_decls.spl` `parse_fn_decl` consumed the `me` keyword and
  kept no marker; every module-level route reaches it (the plain `me` branch in
  `enum_module_body.spl`, `static me`, and the `@effect`/`@rt`/`@advice`/`@noalloc`/`@gpu`
  decorator routes). The decl's ASYNC slot cannot carry it: for a method that slot is the
  0/1/2 receiver mode, but for a free function it is read as `is_async`
  (`convert_decl_fn`, `shb_extractor`, the `eval_calls` fast path).
- `_FlatAstBridge/convert_nodes.spl` `convert_decl_fn` passed a literal `false` for
  `is_mutable`, so `HirFunction.is_mutable` was false and `call_hir_function` never set
  `copy_receiver`.

Fix: `DECL_FLAG_FREE_ME` (`core/_Ast/decl_nodes.spl`, `decl_set_free_me` /
`decl_get_is_free_me`, carried by the flat-pool blob with the other `decl_flags`) is set
by `parse_fn_decl` when the declaration opens with `me`, and becomes
`ParserFunction.is_mutable` in the bridge (methods keep their own mode-2 override in
`convert_decl_method_fn`). Evidence on the seed (source-built pipeline):
`test/01_unit/compiler/frontend/free_me_fn_is_mutable_spec.spl` (plain and decorated `me`)
and `test/01_unit/compiler/backend/interpreter_free_me_receiver_copyback_e2e_spec.spl`
went red to green. `HirFunction.is_mutable` now also reaches MIR for free `me`: its `self`
takes the same no-copy binding as a free function's `mut` struct parameter
(`function_lowering.spl`, `is_me_receiver`); the native lane is not re-verified.

Related gaps found while fixing, not fixed here:

- `pub me f(self: T)` at module level reports `expected declaration after visibility
  modifier` in the self-hosted parser (`parse_module_decl_with_visibility` has no `me`
  arm; recovery still yields the function). No source in `src/` uses it.
- The direct spec also fails on the Rust seed. Probes: a free `me` writes back when the
  seed runs `main` through its JIT, or interprets a script with no `std.spec` import; it
  loses the write when `std.spec` is imported and the run falls back to the seed
  interpreter (`[engine-demotion]`). Without the import the seed interpreter also writes
  back a struct argument of a plain `fn`. Likely cause: the Rust parser routes a
  top-level `me` to `parse_function`, so `is_me_method` stays false and
  `function_exec.rs` `func_has_writeback_candidates` does not treat `self` as a `me`
  receiver.

## Impact

`#17196` introduced exactly this wrapper shape in
`src/compiler/99.loader/module_loader_compat.spl` (`me moduleloader_begin_bound_execution_v3(self: ModuleLoader, …)`
around lines 2167 and 2175, and siblings). Any run of those wrappers on the self-hosted
interpreter loses the loader's state changes.

## Closing gate

A direct spec with the free-`me` shape above prints `n=1 cfgx=9` on a Stage 2 binary, and
a plain free `fn f(self: T)` still publishes nothing.

## Stage 2 status (2026-12-15)

Run on `stage2_relctl_3c5bfd1` (sha256 prefix `1a85c2219d96d344`, built before this fix):
the HIR spec no longer reports the 18 `E_ATTR_REQUIRED_UNINIT` errors on its `HirModule`
literal, but stops at runtime with `unbound extern function: rt_enum_discriminant` at
`:35:8`, tracked as `stage2_run_lane_unbound_rt_enum_discriminant_2026-12-15`. The direct spec needs a Stage 2
rebuilt from this fix.

## Review round 2 (Fable NO-GO at 530aa98a9bb)

- `FREE_ME` was missing from `decl_mirror_fields` (`core/_Ast/decl_nodes.spl`), so
  `ast_decl_env_mirror_clear` left it set: under the env-mirrored decl lane
  (`SIMPLE_BOOTSTRAP=1`, `SIMPLE_NATIVE_ARENA_DECLS=0`) a plain `fn` in file B at the
  decl index of file A's free `me` converted with `is_mutable=true`. Fixed; pinned by
  `test/01_unit/compiler/frontend/free_me_fn_env_mirror_spec.spl` (red before, green after).
- Module-level `static me` is pinned as `me` (`is_mutable=true`, `is_static=false`), the
  same rule as module-level `static fn` == `fn`.
- The stale private `parse_fn_decl` in `core/parser_decls_fn.spl` (no caller; every route
  imports the `_ParserDecls/fn_struct_decls.spl` one through `core.parser_decls`) is deleted.
- Gaps filed separately: `backend_interp_free_me_receiver_not_named_self_2026-12-15`,
  `parser_pub_me_module_level_rejected_2026-12-15`,
  `seed_toplevel_me_no_writeback_under_interpreter_2026-12-15`.

## Fable CONDITIONAL GO round (2026-12-15)

- `interpreter_free_me_receiver_copyback_e2e_spec.spl` is held out of the PR: it cannot be
  green on any Stage 2 until `hir_symbol_define_option_get_compared_to_nil_2026-12-15` lands.
  Its seed red->green evidence above stands.
- Direct spec case 2 now computes the index with a `me` picker instead of a module-level
  counter (`stage2_spec_closure_module_global_write_lost_2026-12-15`); the hir spec matches on
  the `Result` instead of `to_equal(Ok(..))` (`stage2_result_equality_always_false_2026-12-15`).
- Filed: `immutable_receiver_field_passed_to_me_param_no_diagnostic_2026-12-15`,
  `resume_stage3_ignores_compiler_test_rejection_2026-12-15`; matrix refusal recorded in
  `bootstrap_full_cli_does_not_fit_6gb_library_units_no_help_2026-12-07.md`.
