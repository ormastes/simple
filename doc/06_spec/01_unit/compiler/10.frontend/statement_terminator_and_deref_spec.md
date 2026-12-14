# Statement Terminator And Scalar Dereference

> (a) `42 43 44` and `val y = 42 43` parsed silently as juxtaposed statements and ran. A statement must now be followed by a newline, `;`, a dedent, EOF or `else`/`elif`. The tree census found 49 files past the ruling's ~30-hit threshold, so this redeploy reports warning W-STMT-END-001 in both parsers (seed `check_statement_end`, pure `parser_check_statement_end`); the next redeploy turns it into a parse error.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Statement Terminator And Scalar Dereference

(a) `42 43 44` and `val y = 42 43` parsed silently as juxtaposed statements and ran. A statement must now be followed by a newline, `;`, a dedent, EOF or `else`/`elif`. The tree census found 49 files past the ruling's ~30-hit threshold, so this redeploy reports warning W-STMT-END-001 in both parsers (seed `check_statement_end`, pure `parser_check_statement_end`); the next redeploy turns it into a parse error.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/10.frontend/statement_terminator_and_deref_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

(a) `42 43 44` and `val y = 42 43` parsed silently as juxtaposed statements
and ran. A statement must now be followed by a newline, `;`, a dedent, EOF or
`else`/`elif`. The tree census found 49 files past the ruling's ~30-hit
threshold, so this redeploy reports warning W-STMT-END-001 in both parsers
(seed `check_statement_end`, pure `parser_check_statement_end`); the next
redeploy turns it into a parse error.

(b) `1 + * 2` stays grammatical (`1 + (*2)`), but dereferencing a scalar is a
type error: seed HIR lowering (`lower_unary`), the seed interpreter (E1054)
and pure HM inference (`infer_unary_op`).

## Scenarios

### statement terminator (item 3a)

#### warns on juxtaposed statements in the seed run lane

- seed: `val y = 42 43` reports W-STMT-END-001


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("seed: `val y = 42 43` reports W-STMT-END-001")
val (_, out) = run_fixture("stmt_juxtaposed.spl", "default")
expect(out).to_contain("W-STMT-END-001")
```

</details>

#### keeps dependency parser warnings out of seed runs

- load a standard library dependency containing legacy import syntax
   - Expected: code equals `0`
   - Expected: out does not contain `W-STMT-END-001`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("load a standard library dependency containing legacy import syntax")
for mode in ["default", "interpret"]:
    val (code, out) = run_fixture("stmt_dependency_warning.spl", mode)
    expect(code).to_equal(0)
    expect(out).to_contain("result=1")
    expect(out.contains("W-STMT-END-001")).to_equal(false)
```

</details>

#### warns on juxtaposed statements in the pure parser

- pure: one warning per juxtaposed statement
   - Expected: pure_stmt_end_warnings("fn f() -> i64:\n    42 43 44\n") equals `2`
   - Expected: pure_stmt_end_warnings("fn f():\n    val y = 42 43\n    print y\n") equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("pure: one warning per juxtaposed statement")
expect(pure_stmt_end_warnings("fn f() -> i64:\n    42 43 44\n")).to_equal(2)
expect(pure_stmt_end_warnings("fn f():\n    val y = 42 43\n    print y\n")).to_equal(1)
```

</details>

#### does not warn on terminated statements in the pure parser

- pure: newline, `;`, blocks and inline if/else stay silent
   - Expected: pure_stmt_end_warnings("fn f() -> i64:\n    val a = 1; val b = 2\n    a + b\n") equals `0`
   - Expected: pure_stmt_end_warnings("fn f(c: bool) -> i64:\n    if c:\n        1\n    else:\n        2\n") equals `0`
   - Expected: pure_stmt_end_warnings("fn f(c: bool):\n    if c: print 1\n    print 2\n") equals `0`
   - Expected: pure_stmt_end_warnings("fn f(n: i64) -> i64:\n    match n:\n        case 1: 10\n        case _: 20\n") equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("pure: newline, `;`, blocks and inline if/else stay silent")
expect(pure_stmt_end_warnings("fn f() -> i64:\n    val a = 1; val b = 2\n    a + b\n")).to_equal(0)
expect(pure_stmt_end_warnings("fn f(c: bool) -> i64:\n    if c:\n        1\n    else:\n        2\n")).to_equal(0)
expect(pure_stmt_end_warnings("fn f(c: bool):\n    if c: print 1\n    print 2\n")).to_equal(0)
expect(pure_stmt_end_warnings("fn f(n: i64) -> i64:\n    match n:\n        case 1: 10\n        case _: 20\n")).to_equal(0)
```

</details>

### scalar dereference (item 3b)

#### is a type error on the seed JIT lane

- seed HIR: `1 + * 2` no longer reads memory at address 2
   - Expected: code == 0 is false
   - Expected: out does not contain `x=`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("seed HIR: `1 + * 2` no longer reads memory at address 2")
val (code, out) = run_fixture("deref_scalar.spl", "default")
expect(code == 0).to_equal(false)
expect(out).to_contain("dereference")
expect(out.contains("x=")).to_equal(false)
```

</details>

#### is an error on the seed interpreter lane

- seed interpreter: E1054 invalid dereference
   - Expected: code == 0 is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("seed interpreter: E1054 invalid dereference")
val (code, out) = run_fixture("deref_scalar.spl", "interpret")
expect(code == 0).to_equal(false)
expect(out).to_contain("dereference")
```

</details>

#### is a type error in pure HM inference

- pure: deref of i64/text/bool fails, deref of a reference succeeds
   - Expected: deref_ok(HirTypeKind.Int(64, true)) is false
   - Expected: deref_ok(HirTypeKind.Str) is false
   - Expected: deref_ok(HirTypeKind.Bool) is false
   - Expected: deref_ok(HirTypeKind.Ref(HirType(kind: HirTypeKind.Int(64, true), span: sp), false)) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("pure: deref of i64/text/bool fails, deref of a reference succeeds")
expect(deref_ok(HirTypeKind.Int(64, true))).to_equal(false)
expect(deref_ok(HirTypeKind.Str)).to_equal(false)
expect(deref_ok(HirTypeKind.Bool)).to_equal(false)
val sp = Span.new(0, 1, 1, 1)
expect(deref_ok(HirTypeKind.Ref(HirType(kind: HirTypeKind.Int(64, true), span: sp), false))).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
