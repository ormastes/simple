# Seed: `to_be_nil` / `to_be_none` lowered to `== nil`; library helper takes `any?` (2026-12-09)

- **Severity:** P2
- **Status:** fix-implemented-verification-pending (branch `work/seed-option-eq-to-be-none-20261209`)
- **Component:** Rust seed HIR lowering (`expect` predicates); `std.spec` matcher helper
- **Found by:** Fable review of the #15613 stale-reader follow-up

## Summary

1. The seed lowers the arg-less property forms `expect(x).to_be_nil` and
   `expect(x).to_be_none` to a nil comparison:
   `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs:4660`
   (`("to_be_nil" | "to_be_none", None) => Pred::Cmp(BinOp::Eq, Expr::Nil)`;
   Fable cited :4462 on its tree). Owner rule: Optional presence is checked with
   `.is_none()` / `.is_some()`, never by comparing with nil. In compiled Simple
   `None == nil` is false, so this lowering means something different from the
   library matcher.
2. The library matchers (`to_be_nil`, `to_be_none`, `to_be_some` in
   `src/lib/nogc_sync_mut/spec.spl:1744-1775`) all go through
   `fn _expect_is_nil(candidate: any?) -> bool` (`spec.spl:206`). That helper is
   safe code taking `any?`, which breaks the rule that `any` is allowed only
   inside `unsafe`.

## Consequence

`to_be_nil` and `to_be_none` are the same check, and a spec cannot tell a
missing Optional from a nil-valued field. That is why the #15613 follow-up used
`expect(x.is_none()).to_equal(true)` instead of `to_be_none()`.

## Fix scope

Not fixed in the follow-up. The seed lowering should call `.is_none()` (or drop
the special case). The library helper should stop taking `any?` (for example,
generic `T?` matchers), or move into an `unsafe` boundary with a documented
exception.

## Fix (2026-12-09, branch `work/seed-option-eq-to-be-none-20261209`)

- **Seed HIR lowering** (`stmt_lowering.rs`, `try_lower_bdd_matcher_statement`):
  - `to_be_none` / `to_be_some` lower to
    `rt_bdd_expect_truthy_rv(rt_is_none|rt_is_some(subject))`. These are the
    presence builtins that `.is_none()` / `.is_some()` lower to. There is no
    nil comparison.
  - Lowering to the builtins rather than a method call keeps a non-Optional
    subject (such as `expect(0).to_be_some()`) out of the SPL-PAT-001
    receiver check, which would drop the module to the interpreter.
  - `to_be_nil` keeps `== nil`. It is the raw-nil matcher, and the `nil` is
    synthesized by the compiler, not written in safe source.
- **Library** (`src/lib/nogc_sync_mut/spec.spl`):
  - `to_be_none` / `to_be_some` call
    `_expect_is_present(candidate: any?) -> candidate.is_some()`.
  - `to_be_nil` keeps `_expect_is_nil`.
  - Both helpers are `@unsafe(capabilities: [type_erasure])`, and their
    callers wrap the calls in `unsafe(capabilities: [type_erasure])`. So
    `any` and `nil` now appear only inside unsafe scope.
- **Interpreter:** `to_be_nil` and `to_be_none` are separate arms, and the
  negation of `to_be_none` is `to_be_some`.

### Evidence

- `mir/lower/tests/bdd_matcher_boxing.rs`:
  - no `rt_bdd_expect_eq_rv` for `to_be_none` / `to_be_some`;
  - non-Optional subjects lower;
  - `to_be_nil` keeps its nil compare.
- 17-case matrix spec across i64?, Some, held literal, 0, "", array, object
  and nil, with 3 negative cases:
  - identical results on base and fixed in the interpreter and the Rust
    runner (14 pass, 3 negatives fail);
  - JIT spec-entry: base dropped the module to the interpreter; fixed runs it
    natively with the same 14/3.

### Gap

`ExpectHelper.value` is still `any`, because the matcher class is erased.
Generic `T?` matchers would remove it.
