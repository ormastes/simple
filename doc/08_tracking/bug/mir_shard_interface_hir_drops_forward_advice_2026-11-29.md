# MIR-shard interface-only HIR drops HIR-level forward advice (+ static audit of every body consumer)

- **Date:** 2026-11-29
- **Severity:** latent for the full-CLI build, because `src/` has no production `@advice(forward, ...)`.
  The defect is definite at unit level: the red spec below shows the projection hides forwarders.
  Its end-to-end reach depends on an open question. The aspect registry is filled at parse time,
  and it is not proven that it is populated in a shard worker whose HIR comes from the cache.
- **Status:** fixed in source 2026-11-30 (`work/p3-shard-forward-advice-20261130`), options (a) + the
  refusal in (b); see "Fix (2026-11-30)" at the end. Verified on the Rust seed interpreter only
  (diagnostic tier), on pure predicates and HIR lowering. No shard build was run, and the registry
  question below is still open. The `@tag:in-development` tag is removed
- **Spec:** `test/01_unit/compiler/driver/mir_shard_hir_residency_aop_forward_spec.spl`.
  Run on the Rust seed (`~/.cache/cargo-target-wr-seed1126b/release/simple test <spec>`):
  oracle `full HIR has exactly one forward join point` passes; `the interface-only
  projection keeps the forward join point` fails with `expected 0 to equal 1`.
- **Method:** static audit only, no builds. Base `origin/release/1.0.0` `c8f26e0193f`.

## The bug

`hir_module_interface_only_v1` (`src/compiler/80.driver/driver_mir_shard_hir_residency_v1.spl:250`)
replaces every ordinary function body with a unit placeholder. Whether a function
is a forward join point is decided **from its body**:
`forward_join_points_for_module_v1` -> `join_point_forward_target(func.body)`
(`src/compiler/35.semantics/join_point_model.spl:236-248`).

In a shard worker the HIR stage runs the closure-wide validators over the
interface copies, **before** the claim loop reloads bodies:

1. `driver_hir_pipeline_lowering.spl:1793` -> `driver_validate_value_struct_layout_declarations_v1`
   -> `_hir_validate_aspects_scoped_v1` (`driver_hir_pipeline_support.spl:678`) ->
   `validate_aspect_claim_join_points_v1` (`35.semantics/aspect_validation.spl:224-229`).
   A forwarder in any non-entry module no longer counts, so in-scope advice
   reports `error[aspect]: ... no such logical join point exists`. The build
   fails where flag-off succeeds (fail closed, but a divergence).
2. If validation passes (e.g. the forwarder lives in the entry module, or a
   future keep rule retains the body), `aop_weave_forward_advice_cached_v1`
   (`driver_hir_pipeline_support.spl:681`, `cache/aop_match_cache_driver_v1.spl:339`)
   writes woven modules back into `ctx.hir_modules` (`aop_match_cache_driver_v1.spl:328`).
   Then the claim loop **replaces** the claimed module with a fresh decode from the
   HIR cache (`driver_pipeline_lowering.spl:1810-1818`, `hir_cache_reload_body_v1`
   `driver_hir_cache.spl:570`). The cache entry is written during HIR lowering
   (`driver_hir_pipeline_lowering.spl:1639`), before the weave, so the reload
   brings back the unwoven body. The advice disappears from the object silently.

This is one instance of a general hazard: **any post-load HIR rewrite of
`ctx.hir_modules` is lost for a claimed module by the claim-time reload.**
Today there are two such rewrites. NoGC admission (`driver_admit_nogc_param_effects_v1`)
is already refused by the arm predicate (`nogc-strict-module`). The forward
weave is the one left uncovered.

Open question, not settled statically: is the aspect registry
(`10.frontend/aspect_registry.spl:276`, filled at parse time) populated in a
shard worker whose HIR comes entirely from the cache? If it is not, flag-off
shard workers do not weave either, and the gap is older than this flag.

### Fix options (owner decides)
- (a) keep rule: retain the body of every function where
  `join_point_forward_target(body) != JOIN_POINT_NOT_FORWARDER` (cheap; forwarders
  are one call). This fixes (1). It does not fix (2).
- (b) re-run `weave_forward_advice_claim_in_module_v1` on the reloaded module at
  the claim site, or refuse to arm when `aspect_registry_claim_keys()` is non-empty
  (the same pattern as `nogc-strict-module`).
- Minimal and fail-closed: (a) + the refusal in (b).

## Verdict table: every consumer of non-claimed HIR bodies

Bodies are stripped only from `HirModule.functions`. Structs, classes, enums,
traits (including `HirTrait.defaults`), impls, constants, params (including
defaults), symbols and `aop_advices` are carried by value
(`driver_mir_shard_hir_residency_v1.spl:245-264`).

| # | Consumer | Where | Reads provider bodies? | Verdict |
|---|---|---|---|---|
| 1 | HIR forward-advice validation + weave | `driver_hir_pipeline_support.spl:678-683`, `35.semantics/join_point_model.spl:243` | yes (forwarder detection) | **definite bug** at unit level (red spec). End-to-end reach is conditional on the registry question |
| 2 | Claim-time reload discarding post-load HIR rewrites | `driver_pipeline_lowering.spl:1810-1818` | n/a | **definite bug** for the weave. NoGC rewrite already refused (`driver_mir_shard_hir_residency_v1.spl:62`) |
| 3 | Cross-module inlining | `60.mir_opt` has no `HirModule` references. A worker only holds MIR of the modules it claimed, with or without the flag | no | safe (flag-neutral) |
| 4 | Generic instantiation / monomorphization | generics are erased: one body, no specialization (`_MirLowering/function_lowering.spl:1949`, `_MirLoweringExpr/switch_operators_calls.spl:9205`). An uncapped grep of `is_generic_template` / `is_const` / `is_inline` / `type_params` in `50.mir/_MirLowering*` finds no consumer that lowers a provider `HirFunction` body. The keep rule (`:153-155`, `:228-232`) is therefore defensive. Its spec (`mir_shard_hir_residency_keep_rule_spec.spl:132-196`) pins retention and byte-identical consumer MIR, not a reader | no | safe (keep rule is a defensive superset) |
| 5 | Const evaluation / static initializers | `provider_globals.spl:150-160` reads provider `constants` only. `const fn` bodies are kept (`:153-155`). Body walk `mir_global_reference_ids_of_module_v1` (`provider_globals.spl:83`) runs on the module being lowered (full) | no | safe |
| 6 | Trait impl lookup / vtables / thunks | `module_lowering.spl:3314-3345` (`register_native_trait_declarations` / `_implementations` over `traits` / `impls`). Defaults live in `HirTrait.defaults` (untouched) | no | safe |
| 7 | Provider method relocation (lazy/eager) | `module_lowering.spl:3547-3592` `register_provider_method_with_kind_v1` (signature, symbol, link name) | no | safe |
| 8 | Struct/enum layout prescan | `prescan_module_struct_names` (`module_lowering.spl:2223`) uses declarations plus per-fn scalars. The body prescan (`module_lowering.spl:4280`) runs only on the module being lowered | no | safe |
| 9 | Closure / lambda capture typing | `switch_operators_calls.spl:7814-8485` walks the lambda inside the function being lowered | no | safe |
| 10 | Default arguments | `HirParam.default` untouched. `declaration_default_bindings_v1.spl:251` resolves callables by declaration record | no | safe |
| 11 | RTI rows (return types) | `20.hir/return_type_interface_v1.spl:449-474` (signature, `rti_function_is_unannotated` = declared type only) | no | safe |
| 12 | Exact extern provenance | `exact_extern_provenance.spl:122-135`. Externs have no body and are kept | no | safe |
| 13 | Mangling / link names | `mir_provider_function_name(_fields_v1)` (symbol, name, attrs) | no | safe |
| 14 | MIR-level AOP (`on pc{...}` execution advice) | `driver_pipeline_aop.spl:47-55` reads `aop_advices` (kept) and weaves `ctx.mir_modules` | no | safe |
| 15 | `@inline` / `@always_inline` | kept (`func_attr.is_inline`, `:155`). No cross-module HIR inliner exists | no | safe |
| 16 | Provider session key | `module_lowering.spl:29-35` (name/path plus a session counter) | no | safe |
| 17 | Native prelower object cache key | `driver_native_prelower_cache.spl:143-190` (source text digests; `hir_modules` only arity-checked) | no | safe |
| 18 | Self copy of a claimed module left in `mir_feed_modules` | `driver_pipeline_lowering.spl:768` feed is built before the reload. Provider loops skip `provider.name == module.name` (`module_lowering.spl:3322,3340,3545`). Session-indexed loops read declarations only | no (declarations only) | safe today, divergence risk if a future provider loop reads bodies without the self-skip |
| 19 | NoGC param-effect admission | `driver_hir_pipeline_support.spl:402-404`: non-strict modules are admitted unchanged. Strict modules are refused by the arm and also kept by the keep rule (`module.nogc_strict`, `:230`) | strict only | safe (refused) |
| 20 | Effect / RT-criticality / layer-eq validators | `35.semantics/effect_validation.spl` walks bodies (loops, growth, copies). It runs over interface copies, including claimed modules, before the reload | yes (diagnostics) | **divergence risk, diagnostics only**: body-level effect errors in non-entry modules are not reported in a flag-on shard worker. Output-safe if the parent (or a flag-off process) validated the same closure |
| 21 | Collection-policy analysis | `driver_collection_planner.spl:89-95` writes `collection_analyses`, which no consumer reads | yes (dead output) | safe |
| 22 | Bootstrap flat-row lowering | `bootstrap_globals.spl:612` reads flat-row bodies | yes | safe: refused (`bootstrap-flat-rows`, `:73`) |
| 23 | No-source fallback lowering of every feed module | `driver_pipeline_lowering.spl:1999-2032` | yes | safe: only when `ctx.sources.len() <= 0`, never in a shard worker |
| 24 | MIR shard export writer | `driver_mir_shard_export_v1.spl:44-51` encodes the held `ctx.hir_modules` entry in full | yes | safe: refused (`export-writer`, `:64`) |
| 25 | Codegen / backend | `driver_aot_pipeline.spl:210-214` calls `evict_hir()` after MIR for every AOT backend except vhdl and `SIMPLE_BOOTSTRAP_DIRECT_IR=1`. The object emitters consume MIR only | no | safe; vhdl / DIRECT_IR + flag combination unaudited |
| 26 | HIR ownership (borrow) check | `driver.spl:110-118` (`check_hir_ownership_with_live_providers_v1` over all `hir_modules`) is on the interpret pipeline | yes | safe: refused (`not-aot-compile`) |
| 27 | Synthetic driver registration | `synthetic_driver_registration.spl:44` via `apply_synthetic_driver_codegen` (`module_lowering.spl`), on the function being lowered | no | safe |
| 28 | Per-file unit arm (same env var through `file_worker_unit_interface_hir_flag_v1`, `:102-105`) | non-target, non-advice rows load interface-only (`driver_hir_pipeline_lowering.spl:1457-1460`). No claim-time reload, so hazard (2) does not apply. Hazard (1) does: a forwarder in a non-target row is hidden from validation | yes (forwarder detection) | **divergence risk**, same root as row 1 |

## Reproduce

```bash
~/.cache/cargo-target-wr-seed1126b/release/simple test \
  test/01_unit/compiler/driver/mir_shard_hir_residency_aop_forward_spec.spl
# -> 1 passed, 1 failed: "expected 0 to equal 1"
```

An end-to-end reproduction needs a two-module closure: module B has the forwarder
`fn submit_view(n) -> i64: submit_impl(n)`, module A declares
`@advice(forward, submit_view)`, and the native build runs with
`SIMPLE_MIR_SHARD=<i>/<n> SIMPLE_MIR_SHARD_INTERFACE_HIR=1` and the streaming
surfaces route. Expect the `error[aspect] ... no such logical join point`
diagnostic. With flag 0, expect a clean build with the advice woven.

## ARM64 measurements (2026-11-29)

The Linux ARM64 `simple info` build completed with full HIR (`A2-info`) and
with `SIMPLE_MIR_SHARD_INTERFACE_HIR=1` (`B2-info`). Both runs used the same
source snapshot (`6a35209e36af6358229bf23760e3e0bdb62f4095`), self-hosted
compiler (SHA-256 `c7c151462a203bc700d3793c65e917b6df0119efa54a058dccf486c3707b05a0`),
four MIR shards with one worker at a time, two build threads, streaming
surfaces and separate cold build caches at the same path. The enabled run
logged interface-only HIR loads in the MIR workers. Both binaries ran
`--help` successfully and had the same SHA-256
(`12d4f8f2b3637714e7c85066c37f792eb19bd2f7b31ec9b3767bbd499787f314`).

| Measurement | Full HIR | Interface-only HIR |
| --- | ---: | ---: |
| Peak RSS reported by `time -v` | 2,661,996 KiB | 2,316,360 KiB |
| Build scope `memory.peak` | 3,744,829,440 bytes | 3,374,911,488 bytes |
| Elapsed wall time | 7:27.37 | 7:22.84 |

This pair measured a 13.0% reduction in peak RSS and a 9.9% reduction in
build scope peak memory for `simple info`. The full CLI comparison remains
blocked. The scale run stopped at HIR worker profile admission with
`unsupported HIR worker environment key: KIB`. The generic and trait-heavy
baseline failed 44 MIR modules. The separate MIR comparison baseline failed
three MIR modules and its diagnostic link had 15 unresolved symbols. These
failures left no paired full CLI measurement or native qualification result.
The forward-advice regression above remains open.

## Fix (2026-11-30)

- **(a) keep rule, per-file unit arm only.** `hir_function_keeps_body_in_module_v1`
  and `hir_module_interface_only_v1` take `keep_forwarders`. When it is set, a
  body for which `join_point_is_forwarder` holds stays resident, so a forward
  join point survives the projection and closure-wide aspect validation sees
  it (hazard 1, table row 28). The driver passes
  `not mir_shard_hir_residency_armed_v1()` at the cache-miss projection and at
  the streaming cache load (`driver_hir_pipeline_lowering.spl`, through
  `driver_hir_cache.spl`). The flag is the arm, never the registry count: a
  claim can register after a module was projected.
- **(b) refusal.** `mir_shard_hir_residency_refusal_v1` takes
  `any_aspect_claim` (`aspect_registry_claim_keys().len() > 0` at the arm) and
  returns `aspect-advice`, the same pattern as `nogc-strict-module`.
- **(b) guard.** The arm is decided before the first HIR load and the registry
  is filled at parse time, so a claim can appear after the arm.
  `mir_shard_hir_residency_weave_violation_v1` makes that a fatal
  `error[aspect]` at the post-HIR weave site
  (`driver_hir_pipeline_support.spl`) and skips the weave, instead of letting
  the claim-time reload drop it (hazard 2, rows 1 and 2).

So a shard worker that armed has no claim, strips forwarder bodies exactly as
before, and its residency is unchanged by this fix. Only the per-file unit
arm keeps them; measured on six real modules lowered alone, that is 33 of 309
bodies (10.7% by count, each a single call; a constructor wrapper counts as a
forwarder).

Spec `mir_shard_hir_residency_aop_forward_spec.spl` (Rust seed interpreter,
diagnostic): 1 of 2 failed before, 7 of 7 pass after. It pins both arms: with
`keep_forwarders` the join point survives; without it both bodies are
stripped. Negatives: a two-statement body ending in a call is always stripped,
no refusal without a claim, no guard error when unarmed or without a claim.

Still open:
- the refusal and the guard read the parse-time registry; see
  `aspect_registry_unpopulated_in_cache_fed_worker_2026-11-30.md`.
- row 20 (body-level effect diagnostics over interface copies) is unchanged.
- the per-file unit arm got the keep rule only. It has no claim-time reload,
  so hazard 2 does not apply to it today; it also has no `aspect-advice`
  refusal and no weave guard, so if that arm ever gains a reload of
  interface-only rows, the weave would be dropped there exactly as on the
  shard arm.
