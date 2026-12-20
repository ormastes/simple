# Seed: `to_be_nil` / `to_be_none` lowered to `== nil`; library helper takes `any?` (2026-12-09)

- **Severity:** P2
- **Status:** CLOSED (HIR lowering and `unsafe` boundary in PR #15855; erased matcher boundary documented and pinned by spec on `work/subsystem1-lambda-expect-20261212`)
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

### Gap (closed 2026-12-12, `kimi-win-rel100-sub1-lane12`): why `any` stays at the matcher boundary

`ExpectHelper.value` remains `any`. Investigation on `24c435b3092` shows that
generic `T?` / typed presence matchers cannot remove `any` from `std.spec`
without breaking the erased `expect(x).to_be_none()` surface, for three
independent reasons:

1. **Generics are erased today.** `doc/07_guide/language/type_system.md`
   ("Generics are erased today; there is no monomorphization pass yet... a
   generic `T` is still a tagged word at run time") means `ExpectHelper<T>`
   with `value: T` still stores a tagged word at runtime. It renames `any` to
   `T` in source; it does not remove type erasure.
2. **One global slot serves every subject type.** `pub fn expect(value) -> i64`
   (and `expect(value: bool) -> i64`) returns an `i64` token, not
   `ExpectHelper<T>`. `impl ExpectScalarMatcher for i64` dispatches every
   matcher through the single module-global `_expect_helper_slots: [ExpectHelper]`
   (`src/lib/nogc_sync_mut/spec.spl:1495`). One module-level slot holds
   `expect(0)`, `expect("")`, `expect([1])`, `expect(obj)`, `expect(Some(3))`,
   `expect(None)`, and `expect(true)` at once, so its element type must be
   `ExpectHelper<any>` even if the class were generic. Making `expect<T>` return
   `Helper<T>` would break the `i64` matcher-trait surface used by native spec
   wrappers (`src/app/test_runner/common/native_framework_wrapper.spl`).
3. **Non-generic symbol contract + non-Optional subjects.**
   - The self-hosted interpreter resolves matchers by the literal symbol name
     `"ExpectHelper__" + matcher` and `"ExpectHelper__not_"`
     (`src/compiler/10.frontend/core/interpreter/_EvalOps/call_method_eval.spl:636,648`).
     A generic class changes those mangled names and breaks Stage 2/3.
   - `to_be_some` / `to_be_none` / `to_be_nil` must also accept non-Optional
     subjects (`expect(0).to_be_some()`, `expect("").to_be_some()`,
     `expect(0).not_().to_be_nil()`), so the erased boundary receives bare
     scalars as well as `Option<T>` and raw `nil`.

**Resolution: documented `unsafe` boundary, not an open gap.** PR #15855
already moved every `any?` / `nil` inspection out of safe code into the two
`@unsafe(reason: ..., capabilities: [type_erasure])` leaf predicates
`_expect_is_nil` and `_expect_is_present`, with their three call sites in
`ExpectHelper.to_be_nil` / `to_be_none` / `to_be_some` wrapped in
`unsafe(capabilities: [type_erasure]):`. On the seed JIT,
`expect(x).to_be_none()` / `.to_be_some()` lower directly to `rt_is_none` /
`rt_is_some` in HIR without touching `ExpectHelper` at all.

`ExpectHelper.value` now carries a comment stating this contract, and
`test/01_unit/lib/nogc_sync_mut/spec/expect_presence_unsafe_boundary_spec.spl`
pins both the cross-type matcher behavior (Optional, scalar, text, collection,
object, raw `nil`) and the structural `unsafe`-scoped boundary. No production
code change was needed; `simple_nogc_sync_mut` was bumped `1.38.0 -> 1.38.1`
for the comment-only edit in `src/lib/nogc_sync_mut/spec.spl`.
