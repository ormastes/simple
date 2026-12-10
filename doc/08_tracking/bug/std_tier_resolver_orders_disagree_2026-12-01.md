# Tier-less `use std.X`: the module resolvers search the tiers in different orders

- **Id:** std_tier_resolver_orders_disagree_2026-12-01
- **Severity:** P2 (the same tier-less import can bind a different module
  depending on which resolver runs; no wrong value observed yet)
- **Status:** FIXED (2026-12-08) — pure-Simple resolvers aligned to `source_root_std_family_order_v1()`
  (`nogc_async_mut`, `nogc_sync_mut`, `nogc_async_immut`, `common`, `gc_async_mut`,
  `nogc_async_mut_noalloc`); new and migrated code still uses tier-explicit imports per D2.
- **Observed:** 2026-12-01, by reading source at `origin/release/1.0.0`
  `151b7911bc9`. No build or spec was run for this record; only the list
  literals and the loop that consumes each were read.
- **Found by:** `doc/03_plan/language/concurrency/gc_nogc_async_api_unification.md`
  section 1 item 4 (step 0 of that plan).
- **Not a duplicate of:**
  - `tierless_std_import_readdir_order_2026-08-17.md` — fixed readdir order
    inside ONE resolver (the pure-Simple loader) by introducing
    `TIER_PRECEDENCE`; it did not compare that order against the others.
  - `deps_fast_ignores_bare_tier_rooted_imports_2026-09-05.md` — `deps`
    ignoring tier-rooted imports, not the order of tier-less ones.
  - `hir_hand_rolled_module_key_omits_tier_elision_2026-09-01.md` — module
    *key* spelling in 20.hir, not search order.

## The lists

| Resolver | Order for a tier-less `use std.X` |
|---|---|
| `src/compiler/10.frontend/core/interpreter/module_loader_resolve.spl:333-409` (interpreter loader; probes `nam`, `naim`, `nsim`, `nsm`, `cm`, `gam`, ... in this order) | nogc_async_mut, nogc_async_immut, nogc_sync_immut, nogc_sync_mut, common, gc_async_mut, gc_async_immut, gc_sync_mut, gc_sync_immut, nogc_async_mut_noalloc |
| `src/compiler/00.common/source_root_resolution.spl:9-11` `source_root_std_family_order_v1`; same literal at `src/compiler/20.hir/hir_lowering/module_surface_registry_index.spl:392,611` | nogc_async_mut, nogc_sync_mut, nogc_async_immut, common, gc_async_mut, nogc_async_mut_noalloc |
| `src/compiler/99.loader/module_resolver/resolution.spl:716` `TIER_PRECEDENCE` (used by `tier_ordered_subdirs`, `:131`, for candidate selection) | common, nogc_async_mut_noalloc, nogc_sync_mut, nogc_async_mut, gc_async_mut |
| `src/compiler/99.loader/module_resolver/resolution.spl:726` `TIER_DIAGNOSTIC_ORDER_V1` (ambiguity-warning order only; its comment says it "differs from resolution precedence and must not be reused for candidate selection") | common, nogc_sync_mut, nogc_async_mut, gc_async_mut, nogc_async_mut_noalloc |
| Rust seed `src/compiler_rust/compiler/src/module_resolver/resolution.rs:22-27` | nogc_async_mut, nogc_sync_mut, nogc_async_immut, common, gc_async_mut, nogc_async_mut_noalloc |
| Rust seed `src/compiler_rust/compiler/src/interpreter_module/path_resolution.rs:481-486` | nogc_sync_mut, nogc_async_mut, nogc_async_immut, gc_async_mut, nogc_async_mut_noalloc, common |

Five candidate-selection orders, four of them distinct, plus one diagnostic
order. None of them prefers the importer's own tier.

## Consequence

A path present in more than one tier binds differently per resolver. Under
`TIER_PRECEDENCE`, `common` and `nogc_async_mut_noalloc` come first, so
`use std.async.poll` binds `src/lib/nogc_async_mut_noalloc/async/poll.spl`
(both it and `src/lib/nogc_async_mut/async/poll.spl` exist) and
`use std.concurrent.mutex` binds `src/lib/nogc_sync_mut/concurrent/mutex.spl`
rather than `src/lib/nogc_async_mut/concurrent/mutex.spl`. Under the other
candidate lists `nogc_async_mut` wins both. Which list is live depends on
which binary runs the code (seed interpreter, seed native resolver,
pure-Simple loader, HIR surface registry).

In every list `nogc_async_mut` precedes `gc_async_mut`, so adding a
`gc_async_mut` mirror at a path that already exists in `nogc_async_mut` does
not rebind an existing tier-less importer; in the pure-Simple loader it adds
the non-fatal ambiguity warning.

## Fix direction (owner decision needed)

Either one shared order (one literal in `00.common`, consumed by every
resolver including the seed's two lists), or a rule that `std.X` must be
tier-explicit wherever more than one tier defines X. Until then: name the
tier (D2).

## 2026-12-08 ARM64 Verification

Verified on ARM64 Linux (`bin/local/simple` seed `f900ca27a82`, `--mode=interpreter`):

- `test/01_unit/compiler/bootstrap/tier_resolution_order_source_spec.spl`: 1/1 PASS (pins the 6-tier `nogc_async_mut`-first list in `src/compiler/00.common/source_root_resolution.spl:9-11`, `src/compiler/20.hir/`, and `src/compiler_rust/`).
- `test/01_unit/compiler/module_resolver/tierless_std_import_order_spec.spl`: 12/12 PASS (pins the 5-tier `common`-first `TIER_PRECEDENCE` list in `src/compiler/99.loader/module_resolver/resolution.spl:716-722`).
- `src/compiler/10.frontend/core/interpreter/module_loader_resolve.spl:87-98` (`_LIB_FAMILIES`) continues to use a 10-entry family list. Kept open awaiting owner decision D2 to either unify all pure-Simple and `src/compiler_rust/` lists or forbid ambiguous tier-less `std.X` imports.

## 2026-12-08 Resolution (FIX-P2-RESOLVER-JWT)

- Aligned all pure-Simple module resolvers to `source_root_std_family_order_v1()` (`["nogc_async_mut", "nogc_sync_mut", "nogc_async_immut", "common", "gc_async_mut", "nogc_async_mut_noalloc"]`):
  - `src/compiler/10.frontend/core/interpreter/module_loader_resolve.spl`: ordered the 6 canonical tiers first in `_LIB_FAMILIES` ahead of the 4 remaining legacy immut/gc_sync directories.
  - `src/compiler/10.frontend/core/interpreter/module_loader_lazy.spl`: `_lazy_std_candidates` now iterates `_LIB_FAMILIES` instead of duplicating a stale list.
  - `src/compiler/99.loader/module_resolver/resolution.spl`: aligned `TIER_PRECEDENCE` and `is_canonical_tier_v1` to the 6-tier canonical order.
- Verified on ARM64 (`bin/local/simple`, `--mode=interpreter`):
  - `test/01_unit/compiler/bootstrap/tier_resolution_order_source_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/module_resolver/tierless_std_import_order_spec.spl`: 12/12 PASS
  - `test/01_unit/compiler/module_resolver/std_tier_resolver_alignment_spec.spl`: 3/3 PASS (new prevention spec)
  - `test/01_unit/compiler/module_resolver/tier_ambiguity_warning_spec.spl`: 7/7 PASS
  - `test/01_unit/compiler/module_resolver/bare_tier_import_spec.spl`: 2/2 PASS
  - `test/01_unit/compiler/module_resolver/root_lib_shadow_ambiguity_spec.spl`: 3/3 PASS

## 2026-12-10 Concrete instance: `ssr_submitter` and `concurrent.mutex`

`src/lib/gc_async_mut/http_server/ssr_submitter.spl:9` is
`use std.concurrent.mutex.{mutex_new, mutex_with_lock_keeping, Mutex}`, which is
tier-less. Two different modules answer that name:
`nogc_sync_mut/concurrent/mutex.spl` (the 232-line implementation) and
`nogc_async_mut/concurrent/mutex.spl` (17 lines). `gc_async_mut` has no copy.

By reading the source, both resolvers bind the `nogc_async_mut` copy today:
- the aligned pure-Simple order and the lib unit-graph checker start at
  `nogc_async_mut`;
- the Rust seed first tries the importer's own tier
  (`preferred_stdlib_variant`, `interpreter_module/path_resolution.rs`), which
  has no copy here, and then `STDLIB_FAMILY_SEARCH_ORDER`
  (`module_resolver/mod.rs`), which also starts at `nogc_async_mut`.

This was not measured with a probe. The instance is still live in two ways:
- the binding flips if either order changes, or if a `gc_async_mut` copy is
  added;
- the two copies sit in different lib units (`async` and `rt-base`, see
  `doc/05_design/lib/stdlib/semantic_library_units.md`), so the unit that
  `http` depends on is decided by search order rather than by the source text.

Per D2, the fix is to make the import tier-explicit. That is left to the owner
of `ssr_submitter`.

## 2026-12-10 Concrete instances: compiler and app imports (Stage 3 unit graph)

Found while building the compiler/app unit graph gate
(`scripts/check/check-compiler-app-unit-graph.shs`,
`doc/05_design/lib/stdlib/compiler_app_library_units.md` §1, §8). The
disagreement is wider than the tier order: three resolvers bind the same
compiler and app spellings to different files.

- **closure**: `_driver_resolve_entry_import` (80.driver
  `driver_entry_closure_core.spl`), the fallback of
  `driver_resolve_closure_import_v1`, which native-build uses for Stage 2+
  and per-unit closures. The gate models this one.
- **seed**: `path_resolution.rs` (importer directory, ancestors, `src/`,
  `compiler.*`, `src/lib` last, numbered-sibling and dotted fallbacks).
  Not executed: the column comes from the gate's previous model of the seed
  fallbacks or from a review trace, as marked.
- **resolution.spl**: `99.loader` `resolve()` with `stdlib_root = src/lib`
  (importer directory, `src/lib` as written, std tiers, `src/<seg0>`; no
  numbered-compiler table, no terminal-segment stripping).

Measured on `release/1.0.0` after the Stage 1 moves (PR #15916).

**A. `compiler.<x>` outside the numbered-compiler table (12 lines).** The
closure resolver finds no module and strips down to the root facade.

| Importer | Spelling | closure | seed (previous model) | resolution.spl |
|---|---|---|---|---|
| `70.backend/linker/pe_parser.spl:8` | `compiler.linker.pe_inspect` | `src/compiler/__init__.spl` | `70.backend/linker/pe_inspect.spl` | fails |
| `85.mdsoc/transform/feature/mir_to_backend/entity_view/mir_view.spl:8` | `compiler.transform.feature.mir_to_backend.entity_view.mir_program` | `src/compiler/__init__.spl` | `85.mdsoc/transform/feature/mir_to_backend/entity_view/mir_program.spl` | fails |
| `85.mdsoc/transform/feature/mir_to_backend/entity_view/mir_view.spl:9` | `compiler.transform.feature.mir_to_backend.entity_view.mir_debug_info` | `src/compiler/__init__.spl` | `85.mdsoc/transform/feature/mir_to_backend/entity_view/mir_debug_info.spl` | fails |
| `90.tools/sffi_gen/specs/syscalls_core.spl:13` | `compiler.sffi_gen.types` | `src/compiler/__init__.spl` | `90.tools/sffi_gen/types.spl` | fails |
| `90.tools/verify/formal_os_hardware_gate_collectors.spl:17` | `compiler.verify.riscv_scalar_rvfi_formal` | `src/compiler/__init__.spl` | not found | fails |
| `90.tools/verify/riscv_delivery_gate_adapter.spl:3` | `compiler.verify.riscv_scalar_rvfi_formal` | `src/compiler/__init__.spl` | not found | fails |
| `src/app/debug/common/formats/test/macho_roundtrip_spec.spl:23` | `compiler.linker.macho_inspect` | `src/compiler/__init__.spl` | `70.backend/linker/macho_inspect.spl` | fails |
| `src/app/deps/scanner.spl:9` | `compiler.dependency.graph` | `src/compiler/__init__.spl` | `00.common/dependency/graph.spl` | fails |
| `src/app/ffi_gen.specs/syscalls_core.spl:13` | `compiler.ffi_gen.types` | `src/compiler/__init__.spl` | not found | fails |
| `src/app/mcp/nogc_async_mut/main.spl:34` | `compiler.di_runtime` | `src/compiler/__init__.spl` | not found | fails |
| `src/app/mcp/nogc_async_mut/main.spl:35` | `compiler.di_config` | `src/compiler/__init__.spl` | not found | fails |
| `src/app/var/main.spl:14` | `compiler.module_resolver.var_resolution` | `src/compiler/__init__.spl` | `99.loader/module_resolver/var_resolution.spl` | fails |

(Importer paths without `src/` are under `src/compiler/`; the seed column's
paths are under `src/compiler/`.)

**A fixed 2026-12-10** (`closure_resolver_stale_module_binds_root_facade_2026_12_10`):
all 12 lines now use the layer-qualified spelling (`compiler.backend.linker.*`,
`compiler.common.{dependency.graph,di_runtime,di_config}`,
`compiler.tools.{sffi_gen,verify}.*`, `compiler.mdsoc.transform.*`,
`compiler.loader.module_resolver.*`), checked through
`_driver_resolve_entry_import` from each importer directory. The closure
resolver no longer strips a missing module down to a root facade; such a
spelling is now unresolved.

**B. `compiler.mir_opt` (8 lines).** `resolution.spl` binds the
`src/lib/compiler/mir_opt` copy (unit `std-structural`).

| Importer | Spelling | closure | seed (review trace) | resolution.spl |
|---|---|---|---|---|
| `src/compiler/60.mir_opt/__init__.spl:63` | `compiler.mir_opt.optimization_passes` | `src/compiler/60.mir_opt/optimization_passes.spl` | same as closure | `src/lib/compiler/mir_opt/optimization_passes.spl` |
| `src/compiler/60.mir_opt/bulk_copy_elision_spec.spl:20` | `compiler.mir_opt.optimization_passes` | `src/compiler/60.mir_opt/optimization_passes.spl` | same as closure | `src/lib/compiler/mir_opt/optimization_passes.spl` |
| `src/compiler/60.mir_opt/bulk_ops_recognizer_spec.spl:20` | `compiler.mir_opt.optimization_passes` | `src/compiler/60.mir_opt/optimization_passes.spl` | same as closure | `src/lib/compiler/mir_opt/optimization_passes.spl` |
| `src/compiler/60.mir_opt/general_io_passes_spec.spl:6` | `compiler.mir_opt.optimization_passes` | `src/compiler/60.mir_opt/optimization_passes.spl` | same as closure | `src/lib/compiler/mir_opt/optimization_passes.spl` |
| `src/compiler/60.mir_opt/general_patterns.spl:18` | `compiler.mir_opt.optimizer_manifest` | `src/compiler/60.mir_opt/optimizer_manifest.spl` | same as closure | `src/lib/compiler/mir_opt/optimizer_manifest.spl` |
| `src/compiler/60.mir_opt/mir_opt/mod.spl:104` | `compiler.mir_opt.optimization_passes` | `src/compiler/60.mir_opt/optimization_passes.spl` | same as closure | `src/lib/compiler/mir_opt/optimization_passes.spl` |
| `src/compiler/60.mir_opt/optimizer_plugin.spl:11` | `compiler.mir_opt.optimizer_manifest` | `src/compiler/60.mir_opt/optimizer_manifest.spl` | same as closure | `src/lib/compiler/mir_opt/optimizer_manifest.spl` |
| `src/app/cli/p3_groups/group_5.spl:12` | `compiler.mir_opt` | `src/compiler/60.mir_opt/__init__.spl` | `src/compiler/__init__.spl` (climb) | `src/lib/compiler/mir_opt/__init__.spl` |

**C. `common.string_builder` from `src/app` (10 lines).** `src/app/common/
string_builder.spl` and `src/lib/common/string_builder.spl` both exist.

| Importer | Spelling | closure | seed (review trace) | resolution.spl |
|---|---|---|---|---|
| `src/app/ui.render/layout.spl:12` | `common.string_builder` | `src/lib/common/string_builder.spl` | `src/app/common/string_builder.spl` | `src/lib/common/string_builder.spl` |
| `src/app/ui.tui_web/screen_to_html.spl:8` | `common.string_builder` | `src/lib/common/string_builder.spl` | `src/app/common/string_builder.spl` | `src/lib/common/string_builder.spl` |
| `src/app/ui.web/html_css.spl:4` | `common.string_builder` | `src/lib/common/string_builder.spl` | `src/app/common/string_builder.spl` | `src/lib/common/string_builder.spl` |
| `src/app/ui.web/html_css_legacy.spl:6` | `common.string_builder` | `src/lib/common/string_builder.spl` | `src/app/common/string_builder.spl` | `src/lib/common/string_builder.spl` |
| `src/app/ui.web/html_css_legacy_wm.spl:3` | `common.string_builder` | `src/lib/common/string_builder.spl` | `src/app/common/string_builder.spl` | `src/lib/common/string_builder.spl` |
| `src/app/ui_showcase/hosts/host_web.spl:28` | `common.string_builder` | `src/lib/common/string_builder.spl` | `src/app/common/string_builder.spl` | `src/lib/common/string_builder.spl` |
| `src/app/wm_compare/_HtmlCompat/capture_and_compare.spl:32` | `common.string_builder` | `src/lib/common/string_builder.spl` | `src/app/common/string_builder.spl` | `src/lib/common/string_builder.spl` |
| `src/app/wm_compare/_HtmlCompat/ppm_and_widget_pixels.spl:29` | `common.string_builder` | `src/lib/common/string_builder.spl` | `src/app/common/string_builder.spl` | `src/lib/common/string_builder.spl` |
| `src/app/wm_compare/_HtmlCompat/report_and_fixture.spl:32` | `common.string_builder` | `src/lib/common/string_builder.spl` | `src/app/common/string_builder.spl` | `src/lib/common/string_builder.spl` |
| `src/app/wm_compare/site_corpus_compat.spl:5` | `common.string_builder` | `src/lib/common/string_builder.spl` | `src/app/common/string_builder.spl` | `src/lib/common/string_builder.spl` |

**D. `use compiler.core.{..}` (50 lines: c-hir 39, c-frontend 5, app-debug
4, app-mcp 1, app-cli 1).** closure: `src/compiler/10.frontend/core/
__init__.spl` (numbered-compiler table). resolution.spl: fails. seed: a
review trace of the ancestor climb stops at `src/compiler/__init__.spl`
first; not executed.

**E. `interpreter.backend` under `85.mdsoc` (1 line, found 2026-12-10).**

| Importer | Spelling | closure (native) | seed | resolution.spl |
|---|---|---|---|---|
| `test/01_unit/compiler/backend/interpreter_backend_spec.spl:11` | `compiler.mdsoc.feature.codegen.backends.interpreter.backend` | `85.mdsoc/feature/codegen/backends/interpreter/backend.spl` | `85.mdsoc/feature/codegen/backends/interpreter/__init__.spl` (the package facade), then "does not export 'backend'", 0 executed | not traced |

The spec keeps its old spelling `compiler.feature.codegen.backends.interpreter.backend`,
which the seed resolves (13/13 pass) and the native closure resolver cannot
find (Missing). Re-pointing it to the native spelling took the seed run to 0
executed, so it was reverted on `work/closure-resolver-followups-20261210`.
Either spelling is wrong for one resolver until they share one order.

**Does it matter for Stage 3?** Yes for A and D. A self-hosted closure binds
the 12 class-A lines to `src/compiler/__init__.spl`, so the importing unit
depends on `c-api` and does not get the module it names; a seed-built stage
gets the real file (7 of the 12, by the previous model). The unit graph gate
follows the closure resolver, so
these lines show as `-> c-api` edges until the spellings are fixed (or the
table grows). D resolves only under the closure resolver. For B the closure
resolver and the seed agree on `60.mir_opt` (except the exact `compiler.mir_opt`
spelling), and only `resolution.spl` binds the `src/lib` copy. For C the seed
binds a different copy than the other two. Fix direction: one resolver order,
shared by all three (see above).
