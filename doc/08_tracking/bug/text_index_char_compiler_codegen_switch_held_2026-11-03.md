# Held Stage 2 / Stage 3 Switch: `text[i]` -> `char` Compiler Codegen (`text_index_char_compiler_codegen_switch_held_2026-11-03`)

**Status:** BLOCKED (Step 1 of Decision 2026-12-23 implemented and verified 2026-12-27: `rt_string_index_char` in C/Rust/`simple_core` runtimes + env-gated `SIMPLE_TEXT_INDEX_CHAR=1` MIR/LLVM/Cranelift switch, default OFF, plus `10.frontend` `byte_at`/`char_code_at` audit; default flip remains intentionally held for Decision 2026-12-23 Steps 2–4 after Phase 3 / Stage 3 closure check-only 0-error verification).

- **Bug ID:** `text_index_char_compiler_codegen_switch_held_2026-11-03`
- **Severity:** `P1`
- **Status:** `wait-verify` (2026-12-08 ARM64: `text_index_char_switch_readiness_spec.spl` 6/6, `text_index_ruby_semantics_spec.spl` 13/13, `char_int_context_spec.spl` 16/16 PASS; final `50.mir` `Opaque("str")` -> `Char` switch and `eval_builtins.spl:54,63` intentionally held pending Stage 3 completion)
- **Related ADR / Siblings:** `doc/04_architecture/adr/ADR-005-text-index-yields-char.md`, `doc/08_tracking/bug/char_literal_lexer_switch_staged_2026-11-03.md`, `doc/08_tracking/bug/db/text_index_char_int_context_warning_to_error_2026-11-03.sdn`

## Current Implementation Audit (`origin/release/1.0.0`, 2026-11-26)

1. **`30.types` type inference (`src/compiler/30.types/type_infer/inference_expr.spl`):**
   - `CharLit` infers `HirTypeKind.Char` (line 615).
   - Non-slice `text[i]` infers `HirTypeKind.Char` while slice `text[a:b]` infers `HirTypeKind.Str` (lines 822-825).
2. **`20.hir` staged diagnostics (`src/compiler/20.hir/exhaustiveness/`):**
   - `char_int_context.spl` (`W-CHAR-INT-CONTEXT` / `E-CHAR-INT-CONTEXT`, `ci_default_mode() == "warn"`, overrideable via `SIMPLE_CHAR_INT_CONTEXT=error` or `SIMPLE_SAFETY_PROFILE=critical|verified`) catches arithmetic and `.to_i64()`/`.to_int()`/... on `char`/`text[i]` while allowing `.ord()`, `as i64`, `.to_digit()`, `.char_code_at()`, `.byte_at()`, and slicing.
   - `char_condition.spl` (`W-CHAR-CONDITION` / `E-CHAR-CONDITION`, `cc_default_mode() == "warn"`) catches char truthiness (`if c:`, etc.) while allowing explicit comparisons (`c == 'a'`).
3. **`10.frontend` lexer & compiler call sites:**
   - `src/compiler/10.frontend/core/lexer_struct.spl` uses `source_chars: [text]`, slices (`source[start:end]`), and `.byte_at(...)` with zero `[...].to_i64()` sites.
   - `src/compiler/20.hir/` (`hir_definitions.spl`, `hir_forward_lowering.spl`, etc.) uses `for ch in raw` / `rest[ci:ci+1]` with zero `[...].to_i64()` coercions.
   - **Remaining out-of-lane call site flagged for Stage 3 prep:** `src/compiler/10.frontend/core/interpreter/eval_builtins.spl:54,63` (`_eval_parse_i64` still reads `val sign_ch = t[i]` and `val code = t[i].char_code_at(0)`, which should become `t[i:i+1]` / `t.char_code_at(i)` when opening the final switch outside `20.hir`).
4. **`50.mir` frozen-Stage 2 hold (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`):**
   - `expr_dispatch.spl:4911-4944` preserves `rt_index_get` -> `decode_runtime_value(char_at_local, MirTypeKind.Opaque("str"))` so frozen Stage 2 compiling the compiler lexer does not break prematurely.
   - `expr_dispatch.spl:2278,2291-2302` already maps `MirTypeKind.Char` via `rt_char_from_code` (verified via `c.chr()` -> `rt_char_from_code`).

## Verification Evidence (`2026-11-26`, `BF-8`)

- `test/01_unit/compiler/held_verify/text_index_char_switch_readiness_spec.spl` (`6/6` pass, `--mode=interpreter`)
- `test/01_unit/language/text_index_ruby_semantics_spec.spl` (`13/13` pass, `--mode=interpreter`)
- `test/01_unit/compiler/hir/char_int_context_spec.spl` (`16/16` pass, `--mode=interpreter`)

## Decision 2026-12-23 Step 1 Implementation & Verification (`2026-12-27`, `T2-L9`)

1. **Runtime `rt_string_index_char` (zero-allocation `TAG_SPECIAL` `RT_CHAR` per code point, negative index from end, canonical OOB panic):**
   - C runtime: `src/runtime/runtime.h`, `src/runtime/runtime_native.c` (`rt_utf8_decode_lossy_at` + `rt_string_index_char`, `rt_string_to_digit` extended for `RT_CHAR`), regenerated `src/runtime/runtime_alloc_observer.c`.
   - Pure-Simple core runtime: `src/runtime/simple_core/core_string.spl`.
   - Rust seed runtime & SFFI manifest: `src/compiler_rust/runtime/src/value/collections.rs`, `mod.rs`, `src/compiler_rust/runtime/src/lib.rs`, `src/compiler_rust/common/src/runtime_symbols.rs`, `src/compiler_rust/compiler/src/codegen/runtime_sffi.rs`.
2. **Env-gated MIR/LLVM/Cranelift switch (`SIMPLE_TEXT_INDEX_CHAR=1`, default OFF):**
   - `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`: `mir_text_index_char_enabled()` emits `rt_string_index_char` + `MirTypeKind.Char` when `SIMPLE_TEXT_INDEX_CHAR` is `1`/`true`/`on`, while preserving `rt_index_get` + `MirTypeKind.Opaque("str")` 100% unchanged when unset/`0`.
   - `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`: inline `.to_digit()` lowering on `MirTypeKind.Char` receivers.
   - `src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl`, `src/compiler/70.backend/backend/cranelift_codegen_adapter.spl`, `src/compiler/50.mir/array_move/rc_retain_v1.spl`: registered `rt_string_index_char`.
3. **Audited `10.frontend` lexer/parser/interpreter `text[i]` call sites converted to `byte_at`/`char_code_at` (12 files):**
   - `parser_types_expr.spl`, `_FlatAstBridge/convert_nodes.spl`, `core/parser_asm.spl`, `core/parser_decls_types.spl`, `core/type_inference.spl`, `core/types.spl`, `parser/doc_gen.spl`, `parser/partial.spl`, `parser/test_analyzer.spl`, `treesitter/heuristic.spl`, `core/interpreter/_EvalOps/call_method_eval.spl`, `core/interpreter/cli_eval.spl`.
4. **Verification (`linux_aarch64`, `--no-session-daemon`):**
   - `test/01_unit/compiler/held_verify/text_index_char_switch_readiness_spec.spl`: `6/6 PASS`
   - `test/01_unit/compiler/held_verify/text_index_char_env_switch_spec.spl`: `4/4 PASS` (including native `MirToLlvm` + `clang-18` + C-runtime execution for ASCII `'7'`, `'a'`, UTF-8 `'é'`, `.ord()`, `.to_digit()`, and negative index `[-1]`)
   - `test/01_unit/language/text_index_ruby_semantics_spec.spl`: `13/13 PASS`
   - `test/01_unit/compiler/hir/char_int_context_spec.spl`: `19/19 PASS`
