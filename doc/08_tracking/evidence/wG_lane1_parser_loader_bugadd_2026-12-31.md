# Wave G Lane 1 — Method Union Return Types, Module Resolver `clone()`, and `bug-add` Stage-2 Check (2026-12-31)

## Environment & Binaries
- **Base Commit:** `d627bb2671` (`origin/release/1.0.0`)
- **Host:** `linux_x86_64`
- **Interpreter (seed):** `/home/yoon/dev/simple/bin/local/simple` (SHA-256: `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)
- **Admitted Stage-2 LLVM Binary:** `/home/yoon/dev/wt-rel100-wA-lane2/build/stage2_wBC_out/stage2/x86_64-unknown-linux-gnu/simple` (SHA-256: `1bacce42a25058d374350bcebc1689efca3fba2c405d38833ade1828410c5d60`, built from `e2275374477a347aee05e3866551456307de8a80`)

---

## Target 1: `method_union_return_type_refused_in_class_body_2026-12-31` (`open -> verification_pending`)
- **Fix:**
  - `src/compiler/10.frontend/core/parser_decls_use.spl`: switched `parse_class_body_method_typed` parameter types and return type (lines 639, 666, 680) from `parser_parse_type()` to `parser_parse_type_with_union()`, matching `parse_fn_decl`. Covers `class`, `struct`, `impl`, `trait`, `mixin`, and `enum` methods (`fn`, `static fn`, `me`).
  - `src/compiler/10.frontend/core/_ParserDecls/fn_struct_decls.spl`: aligned `parse_extern_fn_decl` parameter/return types to `parser_parse_type_with_union()`.
  - `src/compiler/10.frontend/core/_ParserPrimary/primary_expr.spl`: aligned `parse_fn_lambda_after_kw_typed` (`fn(...) -> R:`) parameter/return types to `parser_parse_type_with_union()` (leaving pipe closures `|x: T|` on single-type `parser_parse_type()`).
  - `test/01_unit/compiler/frontend/parser_union_decl_owner_spec.spl`: updated `parser_decls_use.spl` call-site count expectation from `3` to `6`.
- **Verification (Interpreter + Pure-Simple Parser AST checks):**
  - `test/01_unit/compiler/frontend/parser_union_decl_owner_spec.spl`: **3/3 PASS**
  - `test/01_unit/compiler/frontend/method_union_return_type_repro_spec.spl`: **5/5 PASS** (class, struct, impl, trait signature-only & default-body, 2-way/3-way/generic `Result<T, E> | nil` unions, zero leaked top-level decls, plus interpreter execution)
  - `test/01_unit/compiler/frontend/method_union_return_type_prevention_spec.spl`: **4/4 PASS** (union params + union returns, tuple destructuring inside impl blocks, enum methods + match/closure pipes, multiple trait signature-only methods)
- **Status:** `verification_pending` — awaits a rebuilt Stage-2 compiler binary containing this parser fix before final closure.

---

## Target 2: `module_resolver_clone_unresolved_native_2026-12-31` (`open -> closed`, `allowed_common_global`)
- **Fix:**
  - `src/compiler/99.loader/module_resolver/types.spl`: implemented deep value `clone()` methods on `ManifestAttribute`, `ManifestImportTarget`, `ModulePath`, `CommonUseStmt`, `ExportUseStmt`, `AutoImportStmt`, `ModuleProfile`, `DirectoryManifest`, `ChildModule`, and `ResolvedModule` (plus `_clone_gc_config_opt`).
  - `src/compiler/99.loader/module_resolver/resolution.spl`: replaced `uses.extend(manifest.common_uses.clone())` (line 702) with an explicit `for common_use in manifest.common_uses: uses.push(common_use.clone())` loop so zero unresolved `.clone()` calls remain anywhere in `src/compiler/99.loader/module_resolver/`.
- **Verification:**
  - `test/01_unit/compiler/loader/module_resolver_clone_repro_spec.spl`: **2/2 PASS**
  - `test/01_unit/compiler/loader/module_resolver_clone_prevention_spec.spl`: **3/3 PASS**
  - **Live Admitted Stage-2 LLVM `native-build --backend llvm` Probe** (compiled `compiler.loader.module_resolver` from source with `--source src/compiler --source src/lib --entry-closure`, `174` modules, `151` objects linked):
    - `BUILD_RC=0`, `RUN_RC=0`
    - Exact stdout:
      ```
      load1 ok dom copy=dom
      load2 cached ok dom
      open true
      hidden refused
      resolve ok build/wG_lane1_probes/resroot/src/leaf.spl copy_segs=2
      exports 3 X
      common_uses 1
      missing refused
      ```
- **Status:** `closed` (`allowed_common_global`).

---

## Target 3: `src/app/bug_add/main.spl:179` Stage-2 Typecheck Fix (`bug_add_rc78_ignores_flags_2026-12-23`, kept `verification_pending`)
- **Fix:**
  - `src/app/bug_add/main.spl:179`: replaced `val norm_val = tracking_selector_normalize_value(dim, val_raw)?` (which propagated `text?` inside a `Result<[TrackingScopeSelector], text>` function, failing Stage-2 check with `E1003 [E-RETURN-TYPE]`) with explicit `match` returning `Err("invalid selector value '{val_raw}' for dimension '{dim_raw}'")`.
  - `test/01_unit/app/bug_add/bug_add_flag_validation_spec.spl`: added regression test for invalid `--selector` value rejection.
- **Verification:**
  - Live admitted Stage-2 check: `SIMPLE_LIB=src "$S2" check src/app/bug_add/main.spl` -> **exit 0** (`✓ Semantic check passed with complete syntax and semantic coverage (1 file(s))`).
  - `test/01_unit/app/bug_add/bug_add_flag_validation_spec.spl`: **6/6 PASS**
  - `test/01_unit/app/bug_add/bug_add_dispatch_forward_args_spec.spl`: **4/4 PASS**
  - `test/01_unit/app/bug_add/bug_add_unreadable_db_rejection_spec.spl`: **2/2 PASS**
- **Status:** Kept `verification_pending` (active blocker `blk_full_cli_bug_add` still requires a Stage-4/RC full CLI binary).
