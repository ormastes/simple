# Seed: `to_be_nil` / `to_be_none` lowered to `== nil`; library helper takes `any?` (2026-12-09)

- **Severity:** P2
- **Status:** open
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
