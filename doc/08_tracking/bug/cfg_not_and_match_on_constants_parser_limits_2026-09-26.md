# `@cfg(not(...))` rejected by the deployed parser; `match` on imported constants mis-types

- Status: OPEN (2026-09-26)
- Host: this Linux aarch64 box, deployed compiler `bin/simple`
- Found while building the SOSIX interface slice
  (`src/os/services/sosix/`, lane codex/spipe-local-knowledge-setup).

## Symptom 1 — `@cfg(not(...))` parse error

Any `@cfg(not(<arch>))` line fails to parse, for every arch name tried
(`arm64`, `x86_64`), with the error pointing at the closing paren:

```
[parser_error] line 1:16: unexpected token in expression: ) ')'
```

Repro (isolated `bin/simple check`, also hit inside `src/os` files):

```spl
@cfg(not(arm64))
val MACHINE: text = "unknown"
```

`@cfg(arm64)` on the same construct parses and semantically passes.
`src/os/kernel/ipc/syscall.spl` carries `@cfg(not(x86_64))` lines, so the
form presumably worked under a different compiler generation; the deployed
`bin/simple` rejects it. Impact: conditional else-arms must be spelled
unconditionally or with inverted `@cfg(...)` arms, which is not always
expressible.

## Symptom 2 — `match` on imported `val` constants mis-types

```spl
use os.kernel.errno.*          # wildcard import resolves (named import of
                               # non-pub vals separately flakes with
                               # "missing module surface")
fn name(err: i32) -> text:
    match err:
        case EINVAL: "EINVAL"
        case _: "EUNKNOWN"
```

yields `error[semantic]: type mismatch: expected Optional(Infer), found Bool`
at span 0:0 (useless position). Literal arms instead
(`case 22:`) fail with `expected Int(64), found Int(32)` — integer literal
arms are inferred as i64 and do not unify with an i32 subject.

## Workaround in use

The codebase's proven errno-to-text idiom — i64 parameter + if/elif chain
with literal numbers — is unaffected
(`src/lib/common/wine_posix_adapter.spl::wine_posix_adapter_errno_name`,
`src/os/libc/simpleos_string_search.spl::libc_strerror`). New SOSIX modules
(`src/os/services/sosix/errno_text_v1.spl`,
`src/os/services/sosix/interface_v1.spl`) follow it.

## Ask

1. Parser: accept `@cfg(not(<ident>))` (or document the supported grammar
   and grandfather/repair the syscall.spl usages).
2. Match: allow non-pub `val` constants as case patterns and unify integer
   literal arm width with the subject type.

---

## Resolution notes (2026-12-11, Lane 3 `kimi-win-rel100-sub1-lane3`)

Re-checked against `origin/release/1.0.0` (`ef352ebf18e`) on Windows with the
`release/1.0.0` Rust seed (`src/compiler_rust/target/win-gnu/bootstrap/simple.exe`):

1. **Symptom 1 (`@cfg(not(...))`): already fixed on `release/1.0.0`.**
   `src/compiler/10.frontend/core/parser_preprocessor.spl` evaluates `not`/`!`
   in `_pp_parse_not` (including parenthesized `not(x86_64)` and nested
   `not(not(...))`), and `_pp_extract_paren_condition` balances nested parens.
   `@cfg(not(x86_64))` followed by `val MACHINE: text = "unknown"` now
   preprocesses and parses with zero errors. Previously the spec's `not`
   case only asserted string containment on the literal source text; it is now
   pinned with real `preprocess_conditionals` and `parse_module_silent`
   assertions in `test/01_unit/compiler/semantics/preprocessor_when_cfg_spec.spl`
   and `test/03_system/feature/features/treesitter/treesitter_parser_spec.spl`.

2. **Symptom 2a (imported `val` constants in `match`): already fixed on
   `release/1.0.0`.** `HirLowering.lower_scalar_const_pattern`
   (`src/compiler/20.hir/hir_lowering/_Expressions/expression_components.spl`)
   resolves Capitalized `SymbolKind.Const` names — including lazily registered
   wildcard imports such as `use os.kernel.errno.*` — to
   `HirPatternKind.Literal` rather than a catch-all `Binding`.
   `use os.kernel.errno.*` + `match err: case EINVAL: ...` passes seed
   `check`. Pinned with an in-process two-module HIR + HM regression case in
   `test/01_unit/compiler/30.types/match_literal_and_deref_inference_spec.spl`
   (asserting both `HirPatternKind.Literal` lowering and zero HM errors).

3. **Symptom 2b (`i32` match with literal arms): reproduced and fixed.**
   - Root cause: `HmInferContext.check_expr`
     (`src/compiler/30.types/type_infer/inference_expr.spl`) had no case for
     unsuffixed `HirExprKind.IntLit(value, None)`, so literal patterns fell
     through to `_subsume_fallback`, synthesized `Int(64, true)`, and failed
     strict width equality in `unify` against `Int(32, true)`. In addition,
     `HmInferContext.infer_function`
     (`src/compiler/30.types/type_infer/inference_control.spl`) synthesized the
     function body via `infer_block` and called `subsume(body_ty, return_type)`
     rather than Check mode on the tail, so an `-> i32` match tail also
     synthesized literal arm bodies as `i64`.
   - Fix (body-only in `compiler_hir`; no public interface change):
     - Added private `int_literal_fits_width(value, bits, signed)` and a
       `case IntLit(value, None):` arm in `check_expr` that adopts a concrete
       `HirTypeKind.Int(bits, signed)` expected type when the value fits, and
       rejects out-of-range literals (e.g. `5000000000` on `i32`, `-1` on
       `u8`). Explicitly suffixed literals (`22i64`) still unify strictly.
     - `check_expr`'s `MatchCase` arm checks an unsuffixed `IntLit` arm-body
       tail against the expected integer type after `infer_block` has
       typechecked the arm's statements.
     - `infer_function` checks an annotated function's tail expression with
       `check_expr(fn_.body.value, fn_.return_type)`.
     - MIR already widens narrow integer scrutinees before comparing against
       integer-literal arms (`emit_if_chain_dispatch`), so no MIR change was
       required.

### Verification receipt (2026-12-11)

- `test/01_unit/compiler/semantics/preprocessor_when_cfg_spec.spl`: 26/26 passed.
- `test/01_unit/compiler/30.types/match_literal_and_deref_inference_spec.spl`:
  covers `i32`/`u8` literal arms, typed match tails, out-of-range rejection,
  imported non-pub `val` patterns, and non-pointer `Deref` rejection.
- `test/03_system/feature/features/treesitter/treesitter_parser_spec.spl`:
  includes `@cfg(not(...))` parse reproducers.
