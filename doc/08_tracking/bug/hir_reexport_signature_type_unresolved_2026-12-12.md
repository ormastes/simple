# HIR: sibling callable signature type behind a placeholder surface -> `unresolved type: SdnValue`

- **Date:** 2026-12-12
- **Status:** fixed (pure-Simple compiler, HIR import resolution)
- **Blocks:** Stage 3 self-build (stage2 built by seed from `ec557cbae0b`, compiling `be725ef2100`)

## Symptom
```
error: HIR lowering error in .../src/lib/io_runtime.spl: unresolved type: SdnValue
error: file-worker pool exit=1 failed_modules=1697
```
`src/lib/io_runtime.spl` is a pure `export ... from` facade and never names `SdnValue`.

## Repro (5 min, stage2 compiler)
Entry `use std.sdn.{SdnValue, parse}` built with
`stage2-simple native-build --source src/lib --source test --entry-closure --threads 2 ... --entry <file>`
and `SIMPLE_BOOTSTRAP_DIAG=1` shows:
```
phase3:hir:imports:siblings:start lib.io_runtime
[reexport-hop] facade=lib.sdn wanted=SdnValue ... target_name=lib.common.sdn.value declares=false composites=0 enums=0 ... callables=0
[hir-reexport-chase-unresolved] facade=lib.sdn.__init__ item=SdnValue ...
[hir-callable-dep-origin-unresolved] owner=lib.sdn.__init__ dependency=SdnValue
```

## Root cause
`resolve_package_sibling_symbols` (`src/compiler/20.hir/hir_lowering/_Items/module_import_resolution.spl`)
registers every public symbol of every directory sibling. `src/lib/io_runtime.spl` and
`src/lib/sdn/__init__.spl` are siblings in package `lib`. In the per-file worker,
`lib.common.sdn.value` lies outside io_runtime's closure and is an **empty placeholder
surface**. `register_glob_imported_symbols_depth` already skipped sibling *re-exports*
that target placeholders (`_hir_sibling_reexport_targets_placeholder_v1`), but not sibling
*callables* whose signature names a type the sibling imports from a placeholder
(`parse_file(...) -> Result<SdnValue, text>`, `render_value(value: SdnValue)`).
Materializing their signature dependencies landed on the placeholder and the miss became
a hard `unresolved type` charged to the importer.

## Fix
`_hir_sibling_callable_targets_placeholder_v1` (same file): during sibling registration
(not for explicit globs), a sibling callable whose parameter/return named dependencies
are reachable only through a placeholder surface (direct or via nested re-export hops,
reusing `_hir_sibling_surface_item_targets_placeholder_v1`) is not bound implicitly.
Declared, builtin and qualified names never count; a built origin still binds.

## Specs
- `test/01_unit/compiler/hir/sibling_callable_placeholder_signature_spec.spl` (repro shape)
- `test/01_unit/compiler/hir/sibling_callable_placeholder_signature_general_spec.spl`
  (nested facade hop, `[Kind]`/`Option<Kind>`, enum from a built module still binds)

## Verification (honest)
- Stage 3 log scope: the only hard HIR error class is `src/lib/io_runtime.spl: unresolved type: SdnValue` (x14), so this is the single blocker seen at HIR.
- Repro reproduced on the stage2 compiler in ~5 min (above). The task guess (re-export materialization) was wrong: it is package-sibling registration against a placeholder surface.
- Specs could NOT be executed on this macOS host: the deployed `bin/simple` aborts compiler-importing specs before any assertion (my spec: `unbound extern function: rt_transient_array_scope_state_v1`; the pre-existing `imported_composite_field_package_sibling_spec.spl` fails too: `unresolved type: Module`), and `stage2-simple run` fails on unrelated `E_ATTR_REQUIRED_UNINIT` errors in compiler sources. Verdict line recorded: `SPEC FILE VERDICT: .../sibling_callable_placeholder_signature_general_spec.spl outcome=ERROR ... failed=1` (process exit 1, infra, before the fix revision).
- Not verified: end-to-end Stage 3. stage2-simple has the old compiler baked in; confirming needs a stage2 rebuilt from a tree containing this fix.

## release/1.0.0
release/1.0.0 already carries an independent equivalent fix (`_hir_sibling_callable_targets_placeholder_v1` gated by `_hir_sibling_has_direct_named_placeholder_v1`, direct named-import case only). Only this record and the repro spec were ported; the nested-facade generalization from main (PR #16376) is not ported.
