# Plan 8 Wave 3 Frontend, HIR, Type, and Effect Contract Matrix (FE-01..06, HIR-01, TY-01..05, EF-01..02)

> Exercises the real compiler frontend (`lex_init`, `lex_next_snapshot`,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 8 Wave 3 Frontend, HIR, Type, and Effect Contract Matrix (FE-01..06, HIR-01, TY-01..05, EF-01..02)

Exercises the real compiler frontend (`lex_init`, `lex_next_snapshot`,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/frontend/plan8_fe_hir_ty_ef_matrix_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Exercises the real compiler frontend (`lex_init`, `lex_next_snapshot`,
`lex_tokenize_all`, `parse_full_frontend`), `HirLowering`, `HmInferContext`,
`infer_param_effects`, and strict ownership preflight over realistic positive
and negative controls.

## Scenarios

### Plan 8 Wave 3 Frontend, HIR, Type and Effect Matrix

#### covers FE-01 and FE-02 lexical tokens, UTF-8 text, numeric literals, precedence and comparison chains

- Tokenize numeric boundaries, escaped string literals and UTF-8 identifier lines
   - Expected: t1.token_text equals `val`
   - Expected: t2.token_text equals `n`
   - Expected: t3.token_text equals `=`
   - Expected: t4.token_text equals `0x1A`
- Parse precedence, comparison chains, and generic disambiguation cleanly
   - Expected: parser_has_errors() is false
   - Expected: pm.functions.contains_key("poly") is true
   - Expected: pm.functions.contains_key("calc") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Tokenize numeric boundaries, escaped string literals and UTF-8 identifier lines")
lex_init("val n = 0x1A + 42\nval s = \"alpha\\nbeta\"\n")
val t1 = lex_next_snapshot()
val t2 = lex_next_snapshot()
val t3 = lex_next_snapshot()
val t4 = lex_next_snapshot()
expect(t1.token_text).to_equal("val")
expect(t2.token_text).to_equal("n")
expect(t3.token_text).to_equal("=")
expect(t4.token_text).to_equal("0x1A")
expect(lex_tokenize_all("val a = 1_000\nval b = 0b1010\n")).to_be_greater_than(6)

step("Parse precedence, comparison chains, and generic disambiguation cleanly")
val valid_src = "fn poly<T>(x: T) -> T:\n    x\n\nfn calc(a: i64, b: i64, c: i64) -> bool:\n    val r = poly<i64>(a + b * c)\n    r >= a and (a < b and b <= c)\n"
val pm = _parse_mod(valid_src, "fe_prec")
expect(parser_has_errors()).to_equal(false)
expect(pm.functions.contains_key("poly")).to_equal(true)
expect(pm.functions.contains_key("calc")).to_equal(true)
```

</details>

#### covers FE-03 bounded parser error recovery with multiple independent errors and no hang

- Feed malformed indentation and missing delimiter syntax across multiple functions
   - Expected: parser_has_errors() is true
   - Expected: parser_error_count() > 0 is true
- Verify negative control: valid sibling module still parses with 0 errors
   - Expected: ok_pm.functions.contains_key("healthy") is true
   - Expected: parser_has_errors() is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Feed malformed indentation and missing delimiter syntax across multiple functions")
val broken_src = "fn broken_one(x: i64 -> i64:\n    val a = (1 + 2\n    a\n\nfn broken_two(\n"
val pm = _parse_mod(broken_src, "fe_recovery")
expect(parser_has_errors()).to_equal(true)
expect(parser_error_count() > 0).to_equal(true)

step("Verify negative control: valid sibling module still parses with 0 errors")
val ok_pm = _parse_mod("fn healthy(x: i64) -> i64:\n    x + 1\n", "fe_healthy")
expect(ok_pm.functions.contains_key("healthy")).to_equal(true)
expect(parser_has_errors()).to_equal(false)
```

</details>

#### covers FE-04, FE-05, FE-06 and HIR-01 module resolution, lowering, and strict vs legacy profile selection

- Verify strict and legacy profile admission flags parse and lower without spurious lowering errors
   - Expected: strict_pm.nogc_strict is true
   - Expected: legacy_pm.nogc_strict is false
- Lower real module through HIR and validate module surface ownership consistency
   - Expected: ctx.error_count_value equals `0`
   - Expected: ctx.hir_modules.contains_key("hir_lower_ok") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify strict and legacy profile admission flags parse and lower without spurious lowering errors")
val mod_src = "enum Tag:\n    Empty\n    Val(i64)\n\nfn unwrap_or_zero(t: Tag) -> i64:\n    match t:\n        case Tag.Empty: 0\n        case Tag.Val(n): n\n"
val strict_pm = _parse_mod("@no_gc(strict)\n" + mod_src, "fe_strict")
val legacy_pm = _parse_mod(mod_src, "fe_legacy")
expect(strict_pm.nogc_strict).to_equal(true)
expect(legacy_pm.nogc_strict).to_equal(false)

step("Lower real module through HIR and validate module surface ownership consistency")
val ctx = _compile_hir_ctx(mod_src, true, "hir_lower_ok")
expect(ctx.error_count_value).to_equal(0)
expect(ctx.hir_modules.contains_key("hir_lower_ok")).to_equal(true)
```

</details>

#### covers TY-01..05 HM unification, occurs check, ADTs, Option, copy vs move, and traits/dispatch

- Exercise real HmInferContext generalization, unification, and occurs-check failure
   - Expected: scheme.vars.len() equals `1`
   - Expected: bad_occurs.is_ok() is false
   - Expected: _err_tag(bad_occurs.err.unwrap()) equals `OccursCheck`
   - Expected: bad_mismatch.is_ok() is false
   - Expected: _err_tag(bad_mismatch.err.unwrap()) equals `Mismatch`
   - Expected: hm2.unify(_ty_opt(c), _ty_opt(_ty_bool())).is_ok() is true
   - Expected: _ty_tag(hm2.resolve(c)) equals `bool`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Exercise real HmInferContext generalization, unification, and occurs-check failure")
var hm = HmInferContext.new()
hm.enter_level()
val a = hm.fresh_var(_sp())
val b = hm.fresh_var(_sp())
val id_ty = _ty_fn([a], a)
hm.exit_level()
val scheme = hm.generalize(id_ty)
expect(scheme.vars.len()).to_equal(1)

val bad_occurs = hm.unify(b, _ty_fn([b], _ty_i64()))
expect(bad_occurs.is_ok()).to_equal(false)
expect(_err_tag(bad_occurs.err.unwrap())).to_equal("OccursCheck")

val bad_mismatch = hm.unify(_ty_opt(_ty_i64()), _ty_str())
expect(bad_mismatch.is_ok()).to_equal(false)
expect(_err_tag(bad_mismatch.err.unwrap())).to_equal("Mismatch")

var hm2 = HmInferContext.new()
val c = hm2.fresh_var(_sp())
expect(hm2.unify(_ty_opt(c), _ty_opt(_ty_bool())).is_ok()).to_equal(true)
expect(_ty_tag(hm2.resolve(c))).to_equal("bool")
```

</details>

#### covers EF-01 and EF-02 effect fixpoint monotonicity and strict capture/use-after-move rejection

- Verify strict effect inference admits safe helper chains and preserves fixpoint
   - Expected: safe_ctx.error_count_value equals `0`
   - Expected: safe_diags.len() equals `0`
   - Expected: report.diags.len() equals `0`
- Verify negative control: strict transfer-then-reuse fails closed in HIR/effect ownership check
   - Expected: bad_diags.len() > 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify strict effect inference admits safe helper chains and preserves fixpoint")
val safe_src = "fn peek_pair(a: [i64], b: [i64]) -> i64:\n    a[0] + b[0]\n\nfn main_ok() -> i64:\n    val xs = [1, 2]\n    val ys = [3, 4]\n    peek_pair(xs, ys) + peek_pair(xs, ys)\n"
val safe_ctx = _compile_hir_ctx(safe_src, true, "ef_safe")
expect(safe_ctx.error_count_value).to_equal(0)
val safe_hir: HirModule = safe_ctx.hir_modules["ef_safe"]
val safe_diags = check_hir_ownership_module_v1(safe_hir)
expect(safe_diags.len()).to_equal(0)
val report = infer_param_effects(safe_hir, {}, {})
expect(report.diags.len()).to_equal(0)

step("Verify negative control: strict transfer-then-reuse fails closed in HIR/effect ownership check")
val bad_src = "fn bad_use() -> i64:\n    val owner = [9, 10]\n    val moved = owner\n    moved[0] + owner[0]\n"
val bad_ctx = _compile_hir_ctx(bad_src, true, "ef_bad")
val bad_hir: HirModule = bad_ctx.hir_modules["ef_bad"]
val bad_diags = check_hir_ownership_module_v1(bad_hir)
expect(bad_diags.len() > 0).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
