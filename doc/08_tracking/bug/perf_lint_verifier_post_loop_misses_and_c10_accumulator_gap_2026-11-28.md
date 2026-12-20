# Perf lint: verifier misses builder changes after the loop; growing accumulator (C10) not reported

**Status:** OPEN
**Found:** 2026-11-28, while writing `test/01_unit/compiler/lint/perf_hir_lint_verifier_unit_spec.spl` and `perf_analysis_rule_unit_spec.spl` (seed `simple-local-20261128f`, interpreter).
**Severity:** a wrong `VerifiedSafe` precondition (items 1 to 5) and a missing finding (item 6). No wrong edit has been observed; see "Impact".
**Plan:** `doc/03_plan/compiler/performance_analysis_and_collection_refactoring_2026-11-18.md` (fixtures S01..S18, C10).

## Part A: `perf_hir_lint_verifier_v1.spl` does not see some uses of the builder after the loop

`verify_hir_builder_in_block_v1` reports `post_or_other_mutation = false` for each input below. The lint rule then leaves `external_ref_observes_builder_identity` clear, so the map-loop rewrite can be offered as safe.

Each input is the tail of a function that starts with

```simple
fn f(items: [i64], flag: bool) -> [i64]:
    var out: [i64] = []
    for item in items:
        out.push(item)
```

| # | Statement after the loop | Why it is missed |
|---|---|---|
| 1 | `if flag:` / `    out.push(1)` | The lint-time lowering gives `if` as `HirExprKind.IfChain`. `_expr_mutates_or_escapes_sym` (about lines 304 to 349) has arms for `If` but none for `IfChain`. |
| 2 | `out[0] = 9` | The `Assign` arm (about line 364) only looks at a target that is a plain variable, not an `Index` whose base is the builder. |
| 3 | `other = out` (with `var other: [i64] = []` before) | The `Assign` arm does not check whether the right-hand side is the builder. The `Let` arm (about line 367) does. |
| 4 | `val drop = \: out.pop()` then `drop()` | The lowering leaves `Lambda.captures` empty, so the capture check (about line 325) never fires, and the lambda body is not scanned. |

5. A local declared inside an `if` arm gets no binding. The context walk in `build_hir_fn_perf_context_v1` (about lines 150 to 169) does not enter `IfChain`, so `fn_ctx_has_linear_seq_binding_v1(ctx, "inner")` is false for

```simple
fn g(flag: bool) -> i64:
    if flag:
        val inner: [i64] = []
        return inner.len()
    0
```

This one fails closed (a repeated-scan finding on `inner` is dropped), so it loses a finding and never adds a wrong one.

### Expected

Items 1 to 4: `post_or_other_mutation = true`. Item 5: `inner` is bound as an array.

### Fix direction

Give the post-loop scan and the context walk an `IfChain` arm that visits every arm block and the else block. In the `Assign` arm, treat an `Index` or `Field` target rooted at the builder as a mutation and a right-hand side that is the builder as an escape. Scan a lambda body for the builder symbol instead of relying on `captures`.

### Impact

The map rewrite replaces the declaration and the loop with one `collect()` expression and leaves later statements alone, so items 1 to 3 still produce the same final array after the rewrite. The obligation is still reported as discharged when it was not checked, which is the defect. Item 4 is the one to look at first: a lambda that holds the builder can observe its identity.

## Part B: growing accumulator (plan fixture C10) gives no finding through `lint --profile=perf`

```simple
fn grow(items: [i64]) -> [i64]:
    var acc: [i64] = []
    for item in items:
        acc = acc + [item]
    acc
```

`collect_perf_profile_findings_v1(path, src, PerfLintProfile.PerfFast)` returns no findings for this file. The plan expects `PERF-ALLOC-001` (fold copies a growing accumulator). The default lint does report `COLL001` on the same loop, and since 2026-11-28 the `perf` and `perf-deep` profiles print that too, so the pattern is not silent there; the cost-analysis finding is what is missing.

`detect_hir_growing_accumulators_v1` is called by the pipeline and the rule keeps `PERF-ALLOC-001` findings, so the gap is in the detector's match on the lint-time HIR shape of `acc = acc + [item]` (the seed lowers `+` on arrays to a method call named `merge`; see the `unknown(unresolved_method_merge)` term in PERF-COST-001 bounds).

### Expected

One `PERF-ALLOC-001` finding for `grow` under `perf-fast`, `perf` and `perf-deep`.

## Not in this bug

Fixed on the same day, in the lane that found them: the perf line scanner reading docstring text as code; `commit_perf_safe_edits_for_file_v1` building its fingerprint table from the candidates; a directory path returning `Ok`; a rollback caused by an assembled `@allow(` recorded as a reparse failure.
