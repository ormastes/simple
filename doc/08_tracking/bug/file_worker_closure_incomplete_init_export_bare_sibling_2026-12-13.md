# FILE-WORKER-E-CLOSURE-INCOMPLETE: lib diagnostics `__init__` export routed to the compiler `severity.spl` copy (2026-12-13)

Status: fix-implemented-verification-pending. Option 1 landed: a package
`__init__.spl` export whose sibling exists on disk but is unregistered now
fails closed instead of routing to a same-named module elsewhere (see "Fix
implemented" below). Verification is the next full-CLI admit run. The
production trigger (why the lib sibling is unregistered in that unit) is still
not proven.

## Symptom

This fails the full-CLI native build in the Stage 2 admit matrix, deterministically,
at two release tips:

| Release tip | Failing worker units |
|---|---|
| `8ae6fa5f8144` | owners `1/2@0` and `1/2@1` (two of four worker runs) |
| `9af2176f7e5a` | first unit, log line ~88017 |

```
FILE-WORKER-E-CLOSURE-INCOMPLETE: import-closure surface missing for src/lib/common/diagnostics/__init__.spl;
blocking_target_index=3438 blocking_target=src/lib/common/diagnostics/__init__.spl reachable-gap=unbuilt-dependency
source_index=3438 target_index=1229 inspected_edges=7
source=src/lib/common/diagnostics/__init__.spl target=src/compiler/00.common/diagnostics/severity.spl
```

Log: `build/bootstrap/pinned-src/pinned-<rev>/.simple/storage/build/bootstrap/stage2-compiler-tests/aarch64-unknown-linux-gnu/verification/logs/compiler_cli_build.log`.

`src/lib/common/diagnostics/__init__.spl` has no `use` lines, so the failing edge
is its export route for `export severity.Severity`. That route lands on the
compiler re-export copy (`src/compiler/00.common/diagnostics/severity.spl`,
which itself does `use std.common.diagnostics.severity.{Severity}` and
`export Severity`), not on the package sibling
`src/lib/common/diagnostics/severity.spl`. The unit built the lib sibling, so
the compiler copy stays an unbuilt placeholder and the unit fails closed.

## Mechanism (reproduced)

Export route construction happens in `module_surfaces_freeze`
(`src/compiler/20.hir/hir_lowering/module_surface_registry_index.spl`). It resolves the
qualifier with `module_surface_resolve_export_sibling_key`. For an `__init__.spl`
facade, its probe order is:

1. `module_surface_resolve_relative_key(".severity")`. This tries the physical
   sibling key `lib.common.diagnostics.severity`.
2. `<package of preferred_registry_name>.severity`
3. relative again
4. `<surface.package_name>.severity`
5. **`module_surface_resolve_absolute_key(registry, "severity")`**: a bare,
   directory-blind global lookup.

`src/compiler/00.common/diagnostics/diagnostic.spl:5` is `use severity.Severity`.
That bare import is resolved by the importer-directory sibling fallback, and it
registers the bare alias name `severity` for the compiler copy. Whenever step 1
misses (the lib sibling is not registered under `lib.common.diagnostics.severity`
in the unit registry), step 5 returns `severity`. That is the compiler copy:
a silent wrong-module route across directory trees. The resolver's own policy
comment says "a loud miss is correct here; a silent wrong-module route is the bug".

### Reproduction

The spec below runs on the Rust seed:

```
timeout 1500 <seed> test <spec> < /dev/null
```

| Case | Registry contents | Route target |
|---|---|---|
| Sibling present | `lib.common.diagnostics.__init__`, `lib.common.diagnostics.severity`, `compiler.common.diagnostics.severity` plus bare alias `severity` | `lib.common.diagnostics.severity` (correct, PASS) |
| Sibling absent | same, minus the lib sibling | `severity` (the compiler copy) |

The absent-sibling case returns exactly the production target.

```
use std.spec.{describe, it, expect}
use compiler.common.config.{Logger}
use compiler.frontend.frontend.{parse_full_frontend}
use compiler.frontend.parser_types.{Module}
use compiler.common.driver_core_types.{SourceFile}
use compiler.hir.hir_lowering.module_surface.{module_surfaces_from_modules}

fn init_route_target(with_lib_sibling: bool) -> text:
    val log = Logger(level: 0)
    var modules: Dict<text, Module> = {}
    var sources: [SourceFile] = []
    val init_src = "export severity.Severity\n"
    modules["lib.common.diagnostics.__init__"] = parse_full_frontend(init_src,
        "src/lib/common/diagnostics/__init__.spl", "lib.common.diagnostics.__init__", log)
    sources.push(SourceFile(path: "src/lib/common/diagnostics/__init__.spl",
        content: init_src, module_name: "lib.common.diagnostics.__init__"))
    if with_lib_sibling:
        val lib_src = "pub enum Severity:\n    Error\n"
        modules["lib.common.diagnostics.severity"] = parse_full_frontend(lib_src,
            "src/lib/common/diagnostics/severity.spl", "lib.common.diagnostics.severity", log)
        sources.push(SourceFile(path: "src/lib/common/diagnostics/severity.spl",
            content: lib_src, module_name: "lib.common.diagnostics.severity"))
    val cmp_src = "pub enum Severity:\n    Error\n"
    val cmp_ast = parse_full_frontend(cmp_src, "src/compiler/00.common/diagnostics/severity.spl",
        "compiler.common.diagnostics.severity", log)
    modules["compiler.common.diagnostics.severity"] = cmp_ast
    modules["severity"] = cmp_ast    # bare alias row of the compiler copy
    sources.push(SourceFile(path: "src/compiler/00.common/diagnostics/severity.spl",
        content: cmp_src, module_name: "compiler.common.diagnostics.severity"))
    val reg = module_surfaces_from_modules(modules, sources).unwrap()
    reg.surfaces[reg.index_by_name["lib.common.diagnostics.__init__"]].export_route_target_names[0]

describe "package __init__ export routes to its own sibling":
    it "routes to the physical lib sibling when it is registered":       # PASS
        expect(init_route_target(true)).to_equal("lib.common.diagnostics.severity")
    it "never cross-wires to the bare-named compiler copy when absent":   # FAIL: got "severity"
        expect(init_route_target(false)).to_equal("")
```

## What is not proven

Why `lib.common.diagnostics.severity` is not a registered name in the failing
unit's registry. `add_indexed_canonical_identity` registers the std-folded and
path-derived spellings of every admitted row, so a std-spelled row alone does
not explain it. The phase-2 per-file trace shows the lib sibling being parsed
somewhere in the run, but the log interleaves processes, so it does not show
that the failing unit registered it.

`SIMPLE_COMPILER_TRACE=1` was set for the 9af2176 admit run, but no
`phase2:surface:missing-direct-edge` rows were emitted. The trace switch does
not reach the file-worker unit, which is a second, separate gap.

Things already ruled out:

- **The braced `export pkg.{...}` bug of 2026-11-27.** It has the same blocking
  target but a different edge, and its fix is in.
- **The plain resolver with clean names.** It routes correctly; the
  sibling-present case above passes.
- **A small two-import worker build with the 8ae6fa5 Stage 2 binary.** It passes
  (earlier lane).

## Fix options (owner decision)

1. **Remove the cross-directory fallback.**
   - What: drop or guard step 5 so that, for a package `__init__.spl`, a
     dotted export qualifier never resolves to a module outside the facade's
     directory.
   - Blast radius: many `__init__.spl` files export qualifiers that are not
     physical siblings, so some may depend on step 5. Examples:
     - `src/compiler/70.backend/backend/vhdl/__init__.spl` exports `vhdl_abi`
       and `vhdl_builder`;
     - `src/compiler/70.backend/backend/__init__.spl` exports `cuda` and `vulkan`;
     - `src/app/test_daemon/__init__.spl` exports `app.*`.
   - Validation: needs a full bootstrap admit run.
2. **Remove the trigger at its source.**
   - What: spell `src/compiler/00.common/diagnostics/diagnostic.spl:5` as
     `use compiler.common.diagnostics.severity.{Severity}` (or the std spelling),
     so no bare `severity` alias is registered.
   - Scope: a source-only change. It removes this instance but not the class.
3. **Find why the sibling row is unregistered in the unit.**
   - What: inspect the unit-TLDR plan and row-to-surface binding in
     `driver_source_parse_streaming.spl` /
     `driver_unit_tldr_imports_v1.spl` (`unit_tldr_surface_for_row_indexed_v1`),
     with tracing wired into the file-worker.

## Residual investigation (2026-12-13, static + seed probes)

The production trigger is still not proven. Four candidate causes were ruled
out with throwaway probe specs on the Rust seed (`ff342f3001e9`):

- **Export edges are planned.** `tldr_route_import_specs_v1(src, true)` on the
  real lib `__init__.spl` emits `.severity`, `.span`, `.diagnostic_v1`, and
  the other siblings. `unit_tldr_relative_module_id_v1(".severity", <abs init
  path>)` returns `lib.common.diagnostics.severity`, and the compiler
  `__init__` gives `compiler.common.diagnostics.severity`. Export-only
  siblings do enter the unit TLDR frontier
  (`driver_unit_tldr_imports_v1.spl:319-325, 442-450`).
- **The inventory lookup does not collide.** Two lookups were probed:
  - `unit_tldr_module_paths_v1` and `unit_tldr_module_path_for_v1` map
    `lib.common.diagnostics.severity` to the lib path, whether the compiler
    row is named `severity` or `compiler.common.diagnostics.severity`.
  - Admitted logical ids are distinct: `compiler.common.diagnostics.severity`
    and `lib.common.diagnostics.severity`.

  A compiler row named `common.diagnostics.severity` *would* alias to
  `lib.`/`std.common.diagnostics.severity`
  (`module_surface_logical_alias_candidates_v1`). No source spells that name
  (0 `use common.diagnostics` imports), so it was not pursued.
- **The physical sibling name derives correctly.**
  `module_relative_name_from_path(<snapshot>/src/lib/common/diagnostics/__init__.spl, ".severity")`
  returns `lib.common.diagnostics.severity`.
- **The route resolves for any registered spelling.** In
  `module_surfaces_from_modules`, every name the lib sibling can be registered
  under routes the `__init__` export to `lib.common.diagnostics.severity`. The
  probe covered relative and absolute paths, `__init__` spelled `lib.` or
  `std.` with the `.__init__` suffix, and the sibling spelled `lib.` or `std.`.
  This held even with a bare `severity` alias on the compiler copy. A bare
  package spelling for `__init__` (`std.common.diagnostics`) is rejected by
  the registry, so it is not a route.

So the cross-wire needs the lib sibling to be absent from the unit's frozen
registry, not merely registered under an unexpected name. Candidates that
remain unprobed (they need the real worker):

- the row-to-plan binding `unit_tldr_surface_for_row_indexed_v1`, which takes
  the first `by_module_name` hit before checking the path, so a row could bind
  to another physical surface;
- placeholder rows registered without a physical canonical name.

**Trace route:** `SIMPLE_COMPILER_TRACE` is deliberately refused by the HIR
worker env profile (`phase-c-backend-commands.shs` `env -i` allowlist;
`worker_hir_profile_v1_spec.spl:331`). `SIMPLE_COMPILER_PHASE_PROFILE=1` is
allowed and enables the same `missing-direct-edge` rows. Use it on the next
admit run.

## Next step

Make `SIMPLE_COMPILER_TRACE=1` (or a dedicated switch) reach the file-worker
unit and dump the failing unit's `ordered_names` entries for indices 1229 and
the lib sibling. Then rerun only the full-CLI native-build on the pinned tree,
stopping at the first unit exit.

## Fix implemented (option 1, owner-approved 2026-12-13)

`module_surface_resolve_export_sibling_key`
(`src/compiler/20.hir/hir_lowering/module_surface_registry_index.spl`): for a
package `__init__.spl`, once the relative sibling lookup misses, the later
fallbacks may still find a candidate. If `<dir>/<qualifier>.spl` or
`<dir>/<qualifier>/__init__.spl` exists on disk and the candidate's
`canonical_path` is neither, the route is left unresolved (`""`, index -1)
instead of cross-wiring. When no such sibling file exists, the old bare-name
fallback is unchanged, so `__init__` files exporting genuine non-siblings
(`backend/vhdl`, `backend`, `app/test_daemon`) still resolve.

Regression spec: `test/01_unit/compiler/hir/package_init_export_sibling_bare_name_spec.spl`
(registered sibling, unregistered sibling vs other-directory namesake, genuine
non-sibling).

Close only after a full-CLI admit matrix passes with this change.

## Recurrence in the 20c3a4a admit run, and why fcaff3c closes it (2026-12-13)

The `20c3a4a` admit run (which carries #16545) failed the same way:
`compiler_cli_build.log:87517` names `source_index=3437 target_index=1209
inspected_edges=7`, `source=src/lib/common/diagnostics/__init__.spl`,
`target=src/compiler/00.common/diagnostics/severity.spl`. Both severity files
were registered in that unit (`phase2:surface:file:released` rows seq 1201 and
1532), so the lib sibling was present. The 7th edge is the first export route
(six braced re-exports become imports first), i.e. `export severity.Severity`.

Root cause: at `20c3a4a`, `module_surface_resolve_export_sibling_key`
(`src/compiler/20.hir/hir_lowering/module_surface_registry_index.spl`, init
branch) returned `module_surface_resolve_relative_key(registry, surface,
".severity")` unchecked whenever it was non-empty. That early return ran
before the #16545 fail-closed block, so a relative key naming another file
bypassed it. The Stage 2 binary resolved that key to the compiler copy. The
seed interpreter does not: six naming variants (lib/std spellings, a bare
`severity` alias, the real SCV snapshot paths) all route to the lib sibling on
both `20c3a4a` and `fcaff3c`. So the wrong key is native-only, consistent with
the known Stage 2 transient-scope name-cache class (`module_path_naming.spl`
`_module_logical_name_cache` note).

`fcaff3c` (#16563) already removes the bypass. The init branch accepts a
candidate only when its surface `canonical_path` equals `<dir>/<q>.spl` or
`<dir>/<q>/__init__.spl`. Every other target then passes through the #16545
check, which rejects a non-sibling whenever the sibling exists on disk. A
wrong name can no longer select another file. No further code change: the
remaining proof is a full-CLI admit run at `fcaff3c` or later.

## Recurrence at 969ce7c: fcaff3c did not close it (2026-12-13)

The 969ce7c admit run (which carries #16545 and #16563) failed the same way:
`source_index=3437` (lib `diagnostics/__init__.spl`), `target_index=1209`
(compiler `severity.spl`), `inspected_edges=7`. With the phase profile reaching
the worker this time, the worker 1/2 trace shows:

- `phase2:surface:missing-direct-edge kind=export` from the lib `__init__` to
  the compiler `severity.spl` AND to the compiler `span.spl`. Both are the two
  single-member exports (`export severity.Severity`, `export span.Span`); the
  braced exports are not affected.
- The lib `severity.spl` / `span.spl` were never parsed in that worker (no
  `phase2:surface:file` rows), while the compiler copies were.
- The lib sibling files exist on disk at the snapshot path the worker uses.

The only writer of `export_route_target_indices` is the route loop in
`module_surfaces_freeze` (`module_surface_registry_index.spl`), and both its
branches resolve through `module_surface_resolve_export_sibling_key`, whose
fail-closed check (sibling exists on disk, target path differs -> "") should
make the index -1. So the Stage 2 native worker does not behave as the source
reads; static reading and seed probes cannot say which step diverges (the
fail-closed probe, the `__init__` candidate check, or the name lookup).

A diagnostic is added: with `SIMPLE_COMPILER_PHASE_PROFILE=1` (allowlisted
for the admit row), any `__init__` export route that leaves its own directory
prints `[init-export-route] init=... item=... target=... target_index=...
target_path=... preferred=... package=... probe=... probe_exists=...`. The
next admit run names the target key and the on-disk probe result.
Status unchanged: fix-implemented-verification-pending.

## Root cause confirmed by the 3dbbef6 trace (2026-12-13)

The #16581 trace in the 3dbbef6 admit run printed:

```
[init-export-route] init=src/lib/common/diagnostics/__init__.spl item=severity.Severity
  target=severity.Severity target_index=1215
  target_path=src/compiler/00.common/diagnostics/severity.spl
  preferred=lib.common.diagnostics package=lib.common.diagnostics
  probe=src/lib/common/diagnostics/severity.spl probe_exists=true
```

The same happened for `span.Span`. The wrong route comes from the `whole_target` branch of
`module_surfaces_freeze`. That branch passes the WHOLE item `severity.Severity` to
`module_surface_resolve_export_sibling_key` as its qualifier. The fail-closed check
then probed `<dir>/severity/Severity.spl`, which never exists, so it let the
absolute key `severity.Severity` through. In the Stage 2 worker that key matches
the compiler copy (index 1215). `file_exists` is correct here: `probe_exists=true`.

Fix: the resolver now also checks the qualifier's first segment. When
`<dir>/<first>.spl` or `<dir>/<first>/__init__.spl` exists on disk, a target
outside the package directory is rejected. The whole-item route then falls
through to the qualifier/member split, which resolves to the lib sibling.
Cross-directory exports with no on-disk first-segment sibling, such as
`99.loader/runtime/__init__.spl` exporting `compiler.loader.*`, are unchanged.
The new spec case is
`package_init_export_sibling_bare_name_spec` "rejects a whole-item registry
row that leaves the package directory".

Status unchanged: fix-implemented-verification-pending (needs a passing full-CLI
admit run at or after this fix).

## Root-relative sibling comparison (review follow-up, 2026-12-13)

Review of #16545/#16563/#16618 found that the sibling checks compared
`canonical_path` by exact string and `starts_with`. Admitted roots include both
the SCV snapshot and the checkout, so an `__init__` and its true sibling
registered under different roots was rejected. The checks now compare
root-relative paths (`_msri_same_source_path_v1`, `_msri_path_under_dir_v1`,
built on `module_surface_scv_snapshot_split_v1`); a sibling in another checkout
or directory is still rejected. Spec case: "accepts the true sibling registered
under the SCV snapshot root". The trace's whole-item route also reuses its one
registry lookup instead of doing a second one.

Status unchanged: fix-implemented-verification-pending.

Second review pass: root-relative keys are used only when both paths provably
name one tree, meaning the same snapshot root, or a snapshot plus a checkout path
under that snapshot's own checkout root. Snapshots of different checkouts,
different revisions, and bare `scv-revision-*` roots with no checkout keep the
full normalized paths, so they fail closed. The helpers are public as
`module_surface_same_source_path_v1` / `module_surface_path_under_dir_v1` and
pinned by absolute-path spec cases.
