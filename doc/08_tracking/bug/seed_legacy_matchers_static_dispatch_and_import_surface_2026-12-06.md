# Seed interpreter: legacy std.spec.matchers — static dispatch + import surface (2026-12-06)

Status: open (findings; two owner decisions needed). Recorded from the
release/1.0.0 Windows sweep (infratools lane tag on
`test/01_unit/spec/matchers_spec.spl`): "seed interpreter cannot dispatch the
bundled legacy matcher modules (unknown static method success on class
MatchResult; trait method `matches` not found on EqMatcher and siblings)".
The spec stays `@tag:in-development`; this doc is the diagnosis.

## Findings (validated on a debug build of this branch, 2026-12-06)

The 61 failures decompose into TWO independent defects, neither of which is
a small seed-dispatch fix:

### 1. Import surface: `std.spec.matchers` resolves to the FILE, the matcher constructors live in the PACKAGE

`src/compiler_rust/lib/std/src/spec/` contains BOTH `matchers.spl` (72 lines:
`MatchResult` + `trait Matcher`) and `matchers/` (`__init__.spl` re-exporting
`eq`/`gt`/`include`/... from `core.spl`, `boolean.spl`, ...). Resolution is
"file wins over a same-named package directory" (path_resolution.rs), and the
self-hosted resolver documents the same order
(`module_loader_resolve.spl`: `<name>.spl` then `<name>/__init__.spl`), so
`use std.spec.matchers.{eq, ...}` binds against the FILE, which provides
none of those names:

```
[use-warning] `eq` is named in `use std.spec.matchers.{...}` but module
`std.spec.matchers` (.../spec/matchers.spl) does not provide it
```

The unbound names then capture whatever else is in scope — the tier
`std.spec`'s `eq`, which returns the builtin `Value::Matcher` — and
`matcher.matches(x)` dies with "method `matches` not found on type `matcher`
(receiver value: <matcher>)". This is the "trait method `matches` not found
on EqMatcher" half of the tag: the receiver never IS an `EqMatcher`.

Making the spec green needs a resolution-semantics decision (merge a
same-named file+package surface? prefer the package for braced imports with
missing names?) or a legacy-layout change (re-export the package from the
file — currently impossible, `use matchers.{...}` from `matchers.spl` is
self-referential; or rename one of the two). Owner decision required; the
same file-wins rule exists in both compilers, so this is not seed-only.

### 2. Static dispatch: the legacy no-`static` impl fns get an auto-injected `self`

`parse_indented_impl_body`
(src/compiler_rust/parser/src/types_def/trait_impl_parsing.rs:189) makes only
constructor-named fns implicitly `static`; every other `fn` in an `impl`
block gets `self` injected at index 0. The vendored `impl MatchResult:`
block is written in the old dialect (`fn success() -> MatchResult:` with no
`static` and no `self`), so the registered def is
`success(static=false, self=true)` — probe on the failing call
(SIMPLE_DEBUG_DUPDISPATCH `[static-miss]`):

```
class=MatchResult method=success candidates=0 class_def.methods=0
threaded_impl=[new(static=true,self=false),success(static=false,self=true),
failure(static=false,self=true),is_success(static=false,self=true),...]
```

`handle_constructor_methods`' static filter
(`m.is_static || no self param`) therefore rejects every legacy static-style
method; only `new` (constructor-name rule) passes, which is why
`MatchResult.new(..)` works and `MatchResult.success()` reports
"unknown static method success on class MatchResult". The same
self-injection exists for `EqMatcher.matches` etc.

Notably `MatchResult.success()` DOES dispatch in a minimal closure (probe:
`use std.spec.matchers.{Matcher, MatchResult}` + one call returns 7), so a
tolerant path exists (most likely the mangled `MatchResult__success` free
fn the module evaluator registers); in the full spec closure the call
routes into the strict `handle_constructor_methods` branch instead, whose
error masks it. Which path a call takes depends on registry state — the
same order-dependence family as
seed_overload_owner_flattened_param_order_dependent_rejection_2026-12-06.

Making the spec green needs a dialect decision: either the parser stops
injecting `self` for impl fns that never reference it (pure-Simple parser
behavior should be checked first — the injection is documented as the seed
parser's rule), or static dispatch grows an "unbound self" fallback for
arity-matching calls (binds `self` to nil; bodies that read `self` then fail
at field access instead of "unknown static method"), or the legacy modules
are updated to `static fn`. Owner decision required.

## What was changed in this lane

Only diagnostics: the `[static-miss]` trace at the
`handle_constructor_methods` miss site (behind `SIMPLE_DEBUG_DUPDISPATCH`)
prints the candidate count and the threaded/global impl-method registries
with `static`/`self` flags — the probe above. A candidate-pool extension
(GLOBAL_IMPL_METHODS fallback) was tried and REVERTED: the probe showed the
threaded map already holds the methods; the filter, not the map, rejects
them, so the fallback changed nothing.

## Unblock conditions

1. Owner decision on file+package same-name resolution for braced imports
   (defect 1), then
2. owner decision on the legacy static-style impl dialect (defect 2).
3. Re-run `simple test test/01_unit/spec/matchers_spec.spl`; untag when
   63/63.
