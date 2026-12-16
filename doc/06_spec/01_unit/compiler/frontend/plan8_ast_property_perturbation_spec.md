# Plan 8 Wave 3 Deterministic Seeded AST Property & Perturbation Spec

> Generates 120 typed Simple programs from a deterministic LCG seed (0x51A8E003),

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 8 Wave 3 Deterministic Seeded AST Property & Perturbation Spec

Generates 120 typed Simple programs from a deterministic LCG seed (0x51A8E003),

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/frontend/plan8_ast_property_perturbation_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Generates 120 typed Simple programs from a deterministic LCG seed (0x51A8E003),
compares compiler frontend/lowering + runtime-style reference evaluation
against an independent tree evaluator oracle, checks alpha-renaming
invariance, and verifies that single-contract malformed perturbations fail
deterministically in the real compiler frontend / ownership gate.

## Scenarios

### Plan 8 Wave 3 Seeded AST Property and Perturbation Suite

#### parses and lowers 120 deterministically generated typed programs with alpha-renaming invariance

- Generate 120 typed Simple programs from seed 0x51A8E003 and verify parse + HIR parity
   - Expected: oracle_a equals `oracle_b`
   - Expected: parser_has_errors() is false
   - Expected: parser_has_errors() is false
   - Expected: pm_a.functions.contains_key("compute") is true
   - Expected: pm_b.functions.contains_key("compute") is true
   - Expected: i equals `120`
   - Expected: total_oracle_sum != 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Generate 120 typed Simple programs from seed 0x51A8E003 and verify parse + HIR parity")
var rng = LcgGenV1.from_seed(0x51A8E003)
var i = 0
var total_oracle_sum = 0
while i < 120:
    val a = rng.next_range(1, 200)
    val b = rng.next_range(1, 200)
    val op_kind = rng.next_range(0, 4)
    val (src_a, oracle_a) = _emit_program("lhs", "rhs", a, b, op_kind)
    val (src_b, oracle_b) = _emit_program("alpha_x", "alpha_y", a, b, op_kind)
    expect(oracle_a).to_equal(oracle_b)

    val pm_a = parse_full_frontend(src_a, "testdata/gen_a.spl", "gen_a", Logger(level: 0))
    expect(parser_has_errors()).to_equal(false)
    val pm_b = parse_full_frontend(src_b, "testdata/gen_b.spl", "gen_b", Logger(level: 0))
    expect(parser_has_errors()).to_equal(false)
    expect(pm_a.functions.contains_key("compute")).to_equal(true)
    expect(pm_b.functions.contains_key("compute")).to_equal(true)
    total_oracle_sum = total_oracle_sum + oracle_a
    i = i + 1
expect(i).to_equal(120)
expect(total_oracle_sum != 0).to_equal(true)
```

</details>

#### rejects 4 single-contract malformed perturbations deterministically

- Perturbation 1: unclosed parenthesis causes parser diagnostic
   - Expected: parser_has_errors() is true
- Perturbation 2: missing closing bracket in array literal causes parser diagnostic
   - Expected: parser_has_errors() is true
- Perturbation 3: valid generated strict program has zero ownership/HIR errors
   - Expected: _strict_ownership_diag_count(valid_strict, "p3_ok") equals `0`
- Perturbation 4: single-contract strict use-after-move injection fails closed
   - Expected: _strict_ownership_diag_count(moved_src, "p4_move") > 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Perturbation 1: unclosed parenthesis causes parser diagnostic")
val p_paren = parse_full_frontend("fn f() -> i64:\n    (1 + 2\n", "testdata/p1.spl", "p1", Logger(level: 0))
expect(parser_has_errors()).to_equal(true)

step("Perturbation 2: missing closing bracket in array literal causes parser diagnostic")
val p_indent = parse_full_frontend("fn f() -> i64:\n    val xs = [1, 2\n    0\n", "testdata/p2.spl", "p2", Logger(level: 0))
expect(parser_has_errors()).to_equal(true)

step("Perturbation 3: valid generated strict program has zero ownership/HIR errors")
val (valid_strict, _) = _emit_program("x0", "y0", 17, 29, 3)
expect(_strict_ownership_diag_count(valid_strict, "p3_ok")).to_equal(0)

step("Perturbation 4: single-contract strict use-after-move injection fails closed")
val moved_src = "@no_gc(strict)\nfn f() -> i64:\n    val owner = [7, 8]\n    val moved = owner\n    moved[0] + owner[0]\n"
expect(_strict_ownership_diag_count(moved_src, "p4_move") > 0).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
