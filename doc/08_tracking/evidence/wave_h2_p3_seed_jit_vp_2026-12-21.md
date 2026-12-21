# Wave H2 Verification Evidence — P3 Seed-Rebuild JIT/Lexer/Pattern VP Batch A (2026-12-21)

- **Lane:** Wave H2 (`work/rel100-carbon-wave-h2-p3-seed-jit-vp-20261221`)
- **Base commit (`H_BASE`):** `0c85b401ff89d60236981a5f0caab5b2d4fdec65`
- **Host / environment:** `linux_aarch64` (NVIDIA GB10)
- **Tip Rust seed binary:** `<tip-seed>` (SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`)
- **Cargo runs:** None (per Wave H rule; live verification ran `<tip-seed>` directly with `SIMPLE_LIB=<worktree>/src`).

## Summary

| Bug ID | Priority | Scope | Disposition | Live Evidence Summary |
|---|---|---|---|---|
| `jit_set_literal_global_load_unresolved_2026-12-06` | P3 | `configuration_specific/reviewed`, `stage=seed`, `execution=jit`/`interpreter` | **CLOSED (P3)** | `set_literal_spec.spl` 13/13 PASS (RC=0); new `jit_set_literal_auto_import_spec.spl` 2/2 PASS (RC=0); direct strict Cranelift JIT probes for `s{1, 2, 3}` (`len=3`, `has2=true`, `has9=false`, RC=0) and `Set.from([10, 20, 30])` (`len=3`, `has20=true`, RC=0) run without `Set` import or interpreter demotion. |
| `seed_jit_run_floors_f64_remainder_2026-11-30` | P3 | `configuration_specific/reviewed`, `stage=seed`, `execution=jit`/`interpreter` | **CLOSED (P3)** | New `jit_f64_remainder_trunc_spec.spl` 2/2 PASS (RC=0); `js_arith_sort_spec.spl` 14/14 PASS (RC=0); direct strict Cranelift JIT and interpret probes both yield `r1=-2.0`, `r2=1.0`, `r3=-2.0`, `r4=2.0` (RC=0), matching truncated `fmod` semantics. |
| `str_literal_brace_group_with_escaped_quote_skips_escapes_2026-11-28` | P3 | `configuration_specific/reviewed`, `stage=seed`, `execution=jit`/`interpreter` | **CLOSED (P3)** | `lexer_interp_literal_brace_spec.spl` 8/8 PASS (RC=0); new `str_literal_brace_escaped_quote_probe_spec.spl` 2/2 PASS (RC=0); minimal `#m`/`#q` probe prints `len=72`, `has_lit_bn=false` (RC=0) in both strict JIT and interpret; full CSS `SHEET` prints `has_lit_bn=false` with decoded newlines (RC=0). |
| `seed_spl_pat_001_location_names_importer_file_2026-11-13` | P3 | `configuration_specific/reviewed`, `stage=seed`, `execution=jit`/`interpreter` | **CLOSED (P3)** | `match_some_on_plain_i64_is_compile_error_spec.spl` 5/5 PASS (RC=0); new `spl_pat_001_defining_file_location_spec.spl` 2/2 PASS (RC=0); two-file strict Cranelift JIT probe emits `error[SPL-PAT-001]: .../def_mod.spl:3:9 (fn bad_match)` naming the defining file rather than `main.spl`. |

---

## 1. `jit_set_literal_global_load_unresolved_2026-12-06` — CLOSED (P3)

- **Existing spec (reproducer, interpreter):** `SIMPLE_LIB=<worktree>/src SIMPLE_BINARY=<tip-seed> <tip-seed> test test/03_system/feature/usage/set_literal_spec.spl --mode=interpreter`
  - Result: `SPEC FILE VERDICT: test/03_system/feature/usage/set_literal_spec.spl outcome=OK declared>=13 executed=13 passed=13 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`).
- **New CU-015 spec (prevention, `engine_probe` wrapper on interpreter driving strict JIT + interpret child probes):**
  - `test/01_unit/compiler/jit/jit_set_literal_auto_import_spec.spl`
  - Uses `std.spec.engine_probe.run_under_engine`, temp files under `get_temp_dir()`, cleaned up before `expect(...)`.
  - Result: `SPEC FILE VERDICT: test/01_unit/compiler/jit/jit_set_literal_auto_import_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`).
- **Direct live probes on `<tip-seed>` (`SIMPLE_LIB=<worktree>/src`):**
  - `s{1, 2, 3}` (no explicit `Set` import), `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`: `len=3`, `has2=true`, `has9=false` (`RC=0`, no `GlobalLoad` error, no interpreter demotion).
  - `s{1, 2, 3}` (no explicit `Set` import), `SIMPLE_EXECUTION_MODE=interpret`: `len=3`, `has2=true`, `has9=false` (`RC=0`).
  - `Set.from([10, 20, 30])` (no explicit `Set` import), `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`: `len=3`, `has20=true` (`RC=0`, no demotion).
  - `Set.from([10, 20, 30])` (no explicit `Set` import), `SIMPLE_EXECUTION_MODE=interpret`: `len=3`, `has20=true` (`RC=0`).
- **CU-015 close evidence:**
  - `reproducer=test/03_system/feature/usage/set_literal_spec.spl`
  - `prevention=test/01_unit/compiler/jit/jit_set_literal_auto_import_spec.spl`

## 2. `seed_jit_run_floors_f64_remainder_2026-11-30` — CLOSED (P3)

- **New CU-015 spec (reproducer, `engine_probe` wrapper on interpreter driving strict JIT + interpret child probes):**
  - `test/01_unit/compiler/jit/jit_f64_remainder_trunc_spec.spl`
  - Covers `rem_of(-17.0, 5.0)`, `rem_of(7.0, -3.0)`, `rem_of(-17.0, -5.0)`, `rem_of(17.0, 5.0)` and fractional operands `-5.5/2.0`, `5.5/-2.0`, `-5.5/-2.0`, `5.5/2.0` under strict JIT and interpret.
  - Result: `SPEC FILE VERDICT: test/01_unit/compiler/jit/jit_f64_remainder_trunc_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`).
- **Existing spec (prevention, interpreter):** `SIMPLE_LIB=<worktree>/src SIMPLE_BINARY=<tip-seed> <tip-seed> test test/01_unit/lib/nogc_sync_mut/js/engine/js_arith_sort_spec.spl --mode=interpreter`
  - Result: `SPEC FILE VERDICT: test/01_unit/lib/nogc_sync_mut/js/engine/js_arith_sort_spec.spl outcome=OK declared>=14 executed=14 passed=14 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`).
- **Direct live probes on `<tip-seed>` (`SIMPLE_LIB=<worktree>/src`):**
  - `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`: `r1=-2.0`, `r2=1.0`, `r3=-2.0`, `r4=2.0` (`RC=0`, no demotion).
  - `SIMPLE_EXECUTION_MODE=interpret`: `r1=-2.0`, `r2=1.0`, `r3=-2.0`, `r4=2.0` (`RC=0`).
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/jit/jit_f64_remainder_trunc_spec.spl`
  - `prevention=test/01_unit/lib/nogc_sync_mut/js/engine/js_arith_sort_spec.spl`

## 3. `str_literal_brace_group_with_escaped_quote_skips_escapes_2026-11-28` — CLOSED (P3)

- **Existing spec (reproducer, interpreter):** `SIMPLE_LIB=<worktree>/src SIMPLE_BINARY=<tip-seed> <tip-seed> test test/01_unit/compiler/lexer/lexer_interp_literal_brace_spec.spl --mode=interpreter`
  - Result: `SPEC FILE VERDICT: test/01_unit/compiler/lexer/lexer_interp_literal_brace_spec.spl outcome=OK declared>=8 executed=8 passed=8 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`).
- **New CU-015 spec (prevention, `engine_probe` wrapper on interpreter driving strict JIT + interpret child probes):**
  - `test/01_unit/compiler/lexer/str_literal_brace_escaped_quote_probe_spec.spl`
  - Covers both the minimal `#m`/`#q` reproducer (`len=72`, `has_lit_bn=false`) and the full CSS `SHEET` literal (`has_lit_bn=false`, `has_n_line=true`) in both strict JIT and interpret modes.
  - Result: `SPEC FILE VERDICT: test/01_unit/compiler/lexer/str_literal_brace_escaped_quote_probe_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`).
- **Direct live probes on `<tip-seed>` (`SIMPLE_LIB=<worktree>/src`):**
  - Minimal `#m`/`#q` under `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`: `len=72`, `has_lit_bn=false` (`RC=0`).
  - Minimal `#m`/`#q` under `SIMPLE_EXECUTION_MODE=interpret`: `len=72`, `has_lit_bn=false` (`RC=0`).
  - Full `SHEET` under `SIMPLE_EXECUTION_MODE=interpret`: `has_lit_bn=false`, all `\n` decoded cleanly to newlines (`RC=0`).
- **Additional note:** `test/01_unit/browser_engine/css_rule_body_comment_chrome159_spec.spl` timed out at 45s (`RC=124`) under `--mode=interpreter` and is not claimed as close evidence.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/lexer/lexer_interp_literal_brace_spec.spl`
  - `prevention=test/01_unit/compiler/lexer/str_literal_brace_escaped_quote_probe_spec.spl`

## 4. `seed_spl_pat_001_location_names_importer_file_2026-11-13` — CLOSED (P3)

- **Existing spec (reproducer, interpreter):** `SIMPLE_LIB=<worktree>/src SIMPLE_BINARY=<tip-seed> <tip-seed> test test/01_unit/compiler/hir/match_some_on_plain_i64_is_compile_error_spec.spl --mode=interpreter`
  - Result: `SPEC FILE VERDICT: test/01_unit/compiler/hir/match_some_on_plain_i64_is_compile_error_spec.spl outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`).
- **New CU-015 spec (prevention, `engine_probe` wrapper on interpreter driving strict JIT child probes):**
  - `test/01_unit/compiler/hir/spl_pat_001_defining_file_location_spec.spl`
  - Two-file temp fixture (`def_mod.spl` imported by `main.spl`) covering both statement form (`match x: case Some(v):`) and expression form (`val r = match x: case Some(v):`).
  - Result: `SPEC FILE VERDICT: test/01_unit/compiler/hir/spl_pat_001_defining_file_location_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`).
- **Direct live probe on `<tip-seed>` (`SIMPLE_LIB=<worktree>/src`):**
  - `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`: emits `error[SPL-PAT-001]: .../def_mod.spl:3:9 (fn bad_match): pattern \`Some(_)\` expects Option<T>, found i64 (statement form)` (`RC=1`), naming the defining file `def_mod.spl` rather than `main.spl`.
  - Source confirmation (read-only): all 4 `report_if_never_option_with_owner` `DiagLocation` sites (`src/compiler_rust/compiler/src/hir/lower/expr/control.rs:2180,2295` and `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs:5718,5872`) use `self.body_diagnostic_file()`.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/hir/match_some_on_plain_i64_is_compile_error_spec.spl`
  - `prevention=test/01_unit/compiler/hir/spl_pat_001_defining_file_location_spec.spl`
