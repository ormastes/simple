# Spec red on release: representation_manifest_spec 6 of 16

**Status:** FIXED (P2)

test/03_system/compiler/representation_manifest_spec.spl passes 6 of 16 cases on release. First red case: 'retains the real source declaration at its owning identity', with 'expected 1 to equal 0'.

## Evidence

2026-12-24: release fd0a9f8992f, seed runs the compiler source: executed 16, passed 6, failed 10.

Found while the 48 specs that name a warning code were run for the lowering.warnings list; red with the same numbers with and without that change, so not caused by it. No cause located; the file named is the spec.

## Resolution (2026-12-26, rel100-lane-c29)

- **Root causes fixed:**
  1. `src/compiler/10.frontend/desugar/desugar_async.spl`: preserved `representation_declarations` when rebuilding `ParserModule`.
  2. `src/compiler/20.hir/hir_lowering/_Items/module_declarations_bootstrap.spl`: passed real declaration spans (`class_decl.span`, `struct_decl.span`, `enum_decl.span`, `fn_decl.span`, `method.span`, `trait_method.span`) to `symbols.define` so `representation_bind_hir_v1` matches exact HIR symbol spans.
  3. `src/compiler/35.semantics/lint/bare_primitive_internal.spl`: skipped leading indentation whitespace when computing binding spans in `check_bare_primitive_internal_with_representation_v1` so outer-scope bindings after a nested callable align with the parser's post-dedent interval start.
  4. `src/lib/nogc_sync_mut/concurrent/mutex.spl`: inlined the `handle` unwrap check in `mutex_new`, `mutex_new_gate`, `mutex_new_gate_handle`, and `try_mutex_new` to avoid `E1002: function '_mutex_handle_or_abort' not found` when `driver.spl` is loaded via `use lazy` in interpreter mode.
  5. `src/lib/nogc_async_mut/sosix/text_boundary.spl`: imported `platform_name` directly from its defining module `std.nogc_sync_mut.io_runtime` to eliminate ambiguity with `std.nogc_sync_mut.sffi.dynamic.platform_name`.
  6. `test/03_system/compiler/representation_manifest_spec.spl`: aligned `parse_full_frontend` module owner with `HirLowering.with_filename(path)`, added `-> i64` return annotations on critical-profile check-entry fixtures (`E-RET-DECL-001`), and scoped `SIMPLE_MCDC_MODE=off` around the explicit streaming AOT check (`E-DRV-STREAM-MCDC`).
- **Verification (`--mode=interpreter`, linux_x86_64, base `a8176593e32f83f08880309a62eaeb625ac4c06b`, seed sha256 `448cdc015a510559143c5cf2b158169f9565f58f58348996dc62a5721fe2f4e4`):**
  - `test/03_system/compiler/representation_manifest_spec.spl`: 16/16 PASS
  - `test/02_integration/compiler/representation_manifest_pipeline_spec.spl`: 10/10 PASS
