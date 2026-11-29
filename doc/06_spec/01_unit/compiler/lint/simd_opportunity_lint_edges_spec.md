# L-SIMD: where the SIMD-opportunity lint must stay quiet, and how it reads loops

> The sibling spec shows each of the fourteen L-SIMD rules firing on its target

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 64 | 64 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# L-SIMD: where the SIMD-opportunity lint must stay quiet, and how it reads loops

The sibling spec shows each of the fourteen L-SIMD rules firing on its target

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Requirements | doc/02_requirements/feature/full_pure_simple_simd_bootstrap.md REQ-SIMD-001 |
| Plan | N/A |
| Design | doc/05_design/compiler/simd/simd_lint_design.md |
| Research | doc/03_plan/compiler/simd_opt/simd_fixed_and_scalable_vectors.md |
| Source | `test/01_unit/compiler/lint/simd_opportunity_lint_edges_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

The sibling spec shows each of the fourteen L-SIMD rules firing on its target
loop. A text-based lint is only trustworthy if it also stays quiet on look-alike
text, so this spec pins the other half: the loop-header parsers, the
body-safety scan that rejects calls, I/O, FFI and early exits, every near-miss
that must not produce a suggestion, and the composite entry point that runs all
fourteen rules. Audience: compiler tooling maintainers tuning the heuristics.

Each scenario feeds one line or one small source text to the real helpers and
states the exact verdict. Warning lists are reduced to `code@line` strings so
that the expected value is readable.

## Scenarios

### text search

#### finds the first occurrence and reports a miss as minus one

- hit in the middle, hit at the start, miss, needle longer than haystack, empty needle
   - Expected: _find_substr("abcabc", "ca") equals `2`
   - Expected: _find_substr("abc", "ab") equals `0`
   - Expected: _find_substr("abc", "zz") equals `-1`
   - Expected: _find_substr("ab", "abc") equals `-1`
   - Expected: _find_substr("abc", "") equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
# oracle: _find_substr returns a zero-based index, -1 for a miss, 0 for an empty needle
step("hit in the middle, hit at the start, miss, needle longer than haystack, empty needle")
expect(_find_substr("abcabc", "ca")).to_equal(2)
expect(_find_substr("abc", "ab")).to_equal(0)
expect(_find_substr("abc", "zz")).to_equal(-1)
expect(_find_substr("ab", "abc")).to_equal(-1)
expect(_find_substr("abc", "")).to_equal(0)
```

</details>

### loop header recognition

#### accepts for-range headers written with or without a space before the dots

- 0.. and 0 .. headers are loops; a for over a collection, a while and prose are not
   - Expected: _is_for_range_loop("for i in 0..n:") is true
   - Expected: _is_for_range_loop("for i in 0 ..n:") is true
   - Expected: _is_for_range_loop("for x in xs:") is false
   - Expected: _is_for_range_loop("while i < n:") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("0.. and 0 .. headers are loops; a for over a collection, a while and prose are not")
expect(_is_for_range_loop("for i in 0..n:")).to_equal(true)
expect(_is_for_range_loop("for i in 0 ..n:")).to_equal(true)
expect(_is_for_range_loop("for x in xs:")).to_equal(false)
expect(_is_for_range_loop("while i < n:")).to_equal(false)
```

</details>

#### accepts while headers only when they compare with a spaced less-than

- a < comparison, a <= comparison, a bare condition, a for header
   - Expected: _is_while_range_loop("while i < n:") is true
   - Expected: _is_while_range_loop("while i <= n:") is false
   - Expected: _is_while_range_loop("while true:") is false
   - Expected: _is_while_range_loop("for i in 0..n:") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("a < comparison, a <= comparison, a bare condition, a for header")
expect(_is_while_range_loop("while i < n:")).to_equal(true)
expect(_is_while_range_loop("while i <= n:")).to_equal(false)
expect(_is_while_range_loop("while true:")).to_equal(false)
expect(_is_while_range_loop("for i in 0..n:")).to_equal(false)
```

</details>

<details>
<summary>Advanced: extracts the loop variable of a while header</summary>

#### extracts the loop variable of a while header

- named variable, variable followed by colon, empty variable, non-while line
   - Expected: _extract_while_loop_var("while k < n:") equals `k`
   - Expected: _extract_while_loop_var("while idx") equals `idx`
   - Expected: _extract_while_loop_var("while : x") equals `i`
   - Expected: _extract_while_loop_var("while i<n") equals `i`
   - Expected: _extract_while_loop_var("for i in 0..n:") equals `i`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("named variable, variable followed by colon, empty variable, non-while line")
expect(_extract_while_loop_var("while k < n:")).to_equal("k")
expect(_extract_while_loop_var("while idx")).to_equal("idx")
expect(_extract_while_loop_var("while : x")).to_equal("i")
expect(_extract_while_loop_var("while i<n")).to_equal("i")
expect(_extract_while_loop_var("for i in 0..n:")).to_equal("i")
```

</details>


</details>

#### extracts the upper bound of a while header

- bound ending at colon, at a parenthesis, at the end of text, empty bound, no comparison
   - Expected: _extract_while_range_n("while i < count:") equals `count`
   - Expected: _extract_while_range_n("while i < len)") equals `len`
   - Expected: _extract_while_range_n("while i < m") equals `m`
   - Expected: _extract_while_range_n("while i <  x") equals `n`
   - Expected: _extract_while_range_n("while true:") equals `n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("bound ending at colon, at a parenthesis, at the end of text, empty bound, no comparison")
expect(_extract_while_range_n("while i < count:")).to_equal("count")
expect(_extract_while_range_n("while i < len)")).to_equal("len")
expect(_extract_while_range_n("while i < m")).to_equal("m")
expect(_extract_while_range_n("while i <  x")).to_equal("n")
expect(_extract_while_range_n("while true:")).to_equal("n")
```

</details>

<details>
<summary>Advanced: extracts the loop variable of a for header</summary>

#### extracts the loop variable of a for header

- named variable, variable at end of text, empty variable, non-for line
   - Expected: _extract_loop_var("for k in 0..n:") equals `k`
   - Expected: _extract_loop_var("for kk") equals `kk`
   - Expected: _extract_loop_var("for : x") equals `i`
   - Expected: _extract_loop_var("while i < n:") equals `i`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("named variable, variable at end of text, empty variable, non-for line")
expect(_extract_loop_var("for k in 0..n:")).to_equal("k")
expect(_extract_loop_var("for kk")).to_equal("kk")
expect(_extract_loop_var("for : x")).to_equal("i")
expect(_extract_loop_var("while i < n:")).to_equal("i")
```

</details>


</details>

#### extracts the upper bound of a for header

- bound ending at colon, at a parenthesis, at the end of text, empty bound, no 0.. at all
   - Expected: _extract_range_n("for i in 0..cnt:") equals `cnt`
   - Expected: _extract_range_n("for i in 0..8)") equals `8`
   - Expected: _extract_range_n("for i in 0..cnt") equals `cnt`
   - Expected: _extract_range_n("for i in 0.. x") equals `n`
   - Expected: _extract_range_n("for x in xs:") equals `n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("bound ending at colon, at a parenthesis, at the end of text, empty bound, no 0.. at all")
expect(_extract_range_n("for i in 0..cnt:")).to_equal("cnt")
expect(_extract_range_n("for i in 0..8)")).to_equal("8")
expect(_extract_range_n("for i in 0..cnt")).to_equal("cnt")
expect(_extract_range_n("for i in 0.. x")).to_equal("n")
expect(_extract_range_n("for x in xs:")).to_equal("n")
```

</details>

#### dispatches the generic extractors on the header keyword

- for, while and neither
   - Expected: _extract_loop_var_generic("for k in 0..n:") equals `k`
   - Expected: _extract_loop_var_generic("while j < n:") equals `j`
   - Expected: _extract_loop_var_generic("loop:") equals `i`
   - Expected: _extract_range_n_generic("for k in 0..9:") equals `9`
   - Expected: _extract_range_n_generic("while j < top:") equals `top`
   - Expected: _extract_range_n_generic("loop:") equals `n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("for, while and neither")
expect(_extract_loop_var_generic("for k in 0..n:")).to_equal("k")
expect(_extract_loop_var_generic("while j < n:")).to_equal("j")
expect(_extract_loop_var_generic("loop:")).to_equal("i")
expect(_extract_range_n_generic("for k in 0..9:")).to_equal("9")
expect(_extract_range_n_generic("while j < top:")).to_equal("top")
expect(_extract_range_n_generic("loop:")).to_equal("n")
```

</details>

#### counts leading spaces as one and tabs as four

- spaces, a tab, a mix, no indent
   - Expected: _loop_indent("   x") equals `3`
   - Expected: _loop_indent("\tx") equals `4`
   - Expected: _loop_indent(" \t x") equals `6`
   - Expected: _loop_indent("x") equals `0`
   - Expected: _loop_indent("   ") equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
# oracle: space adds 1, tab adds 4, and the first other character stops the count
step("spaces, a tab, a mix, no indent")
expect(_loop_indent("   x")).to_equal(3)
expect(_loop_indent("\tx")).to_equal(4)
expect(_loop_indent(" \t x")).to_equal(6)
expect(_loop_indent("x")).to_equal(0)
expect(_loop_indent("   ")).to_equal(3)
```

</details>

#### recognises a literal lane bound only when every character is a digit

- digits, a name, a mixed token, empty, blank, a sign, a decimal point
   - Expected: _is_literal_lane_bound("16") is true
   - Expected: _is_literal_lane_bound("n") is false
   - Expected: _is_literal_lane_bound("1x") is false
   - Expected: _is_literal_lane_bound("") is false
   - Expected: _is_literal_lane_bound("  ") is false
   - Expected: _is_literal_lane_bound("-1") is false
   - Expected: _is_literal_lane_bound("1.5") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("digits, a name, a mixed token, empty, blank, a sign, a decimal point")
expect(_is_literal_lane_bound("16")).to_equal(true)
expect(_is_literal_lane_bound("n")).to_equal(false)
expect(_is_literal_lane_bound("1x")).to_equal(false)
expect(_is_literal_lane_bound("")).to_equal(false)
expect(_is_literal_lane_bound("  ")).to_equal(false)
expect(_is_literal_lane_bound("-1")).to_equal(false)
expect(_is_literal_lane_bound("1.5")).to_equal(false)
```

</details>

### unsafe-token detectors

#### flags I/O tokens and ignores comments

- each family of I/O token, a comment, a plain line
   - Expected: _has_io_call("print x") is true
   - Expected: _has_io_call("f.write(x)") is true
   - Expected: _has_io_call("y = rt_file_size(p)") is true
   - Expected: _has_io_call("# print(x)") is false
   - Expected: _has_io_call("y = a[i] + 1") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("each family of I/O token, a comment, a plain line")
expect(_has_io_call("print x")).to_equal(true)
expect(_has_io_call("f.write(x)")).to_equal(true)
expect(_has_io_call("y = rt_file_size(p)")).to_equal(true)
expect(_has_io_call("# print(x)")).to_equal(false)
expect(_has_io_call("y = a[i] + 1")).to_equal(false)
```

</details>

#### flags runtime-prefixed calls and ignores comments and bare names

- a call, a name without parenthesis, a comment, no prefix
   - Expected: _has_sffi_call("rt_alloc(n)") is true
   - Expected: _has_sffi_call("val p = rt_alloc") is false
   - Expected: _has_sffi_call("# rt_alloc(n)") is false
   - Expected: _has_sffi_call("val p = alloc(n)") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("a call, a name without parenthesis, a comment, no prefix")
expect(_has_sffi_call("rt_alloc(n)")).to_equal(true)
expect(_has_sffi_call("val p = rt_alloc")).to_equal(false)
expect(_has_sffi_call("# rt_alloc(n)")).to_equal(false)
expect(_has_sffi_call("val p = alloc(n)")).to_equal(false)
```

</details>

#### allows exactly max, min, abs and clamp as pure scalar calls

- the four names, a longer name that ends in one of them, an unknown name, a call at line start
   - Expected: _is_simd_safe_call("x = max(a, b)", 7) is true
   - Expected: _is_simd_safe_call("x = min(a, b)", 7) is true
   - Expected: _is_simd_safe_call("x = abs(a)", 7) is true
   - Expected: _is_simd_safe_call("x = clamp(a)", 9) is true
   - Expected: _is_simd_safe_call("x = vmax(a, b)", 8) is false
   - Expected: _is_simd_safe_call("x = foo(a)", 7) is false
   - Expected: _is_simd_safe_call("max(a, b)", 3) is true
- a digit, an underscore, an upper-case letter and a non-identifier character before the name
   - Expected: _is_simd_safe_call("x = abs22(a)", 9) is false
   - Expected: _is_simd_safe_call("x = my_max(a)", 10) is false
   - Expected: _is_simd_safe_call("x = Max(a)", 7) is false
   - Expected: _is_simd_safe_call("x = ~max(a)", 8) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("the four names, a longer name that ends in one of them, an unknown name, a call at line start")
expect(_is_simd_safe_call("x = max(a, b)", 7)).to_equal(true)
expect(_is_simd_safe_call("x = min(a, b)", 7)).to_equal(true)
expect(_is_simd_safe_call("x = abs(a)", 7)).to_equal(true)
expect(_is_simd_safe_call("x = clamp(a)", 9)).to_equal(true)
expect(_is_simd_safe_call("x = vmax(a, b)", 8)).to_equal(false)
expect(_is_simd_safe_call("x = foo(a)", 7)).to_equal(false)
expect(_is_simd_safe_call("max(a, b)", 3)).to_equal(true)
step("a digit, an underscore, an upper-case letter and a non-identifier character before the name")
expect(_is_simd_safe_call("x = abs22(a)", 9)).to_equal(false)
expect(_is_simd_safe_call("x = my_max(a)", 10)).to_equal(false)
expect(_is_simd_safe_call("x = Max(a)", 7)).to_equal(false)
expect(_is_simd_safe_call("x = ~max(a)", 8)).to_equal(true)
```

</details>

#### finds calls by an identifier character before the parenthesis

- lower, upper, digit and underscore before the paren, a grouping paren, a paren at column zero
   - Expected: _has_function_call("x = foo(a)") is true
   - Expected: _has_function_call("x = Foo(a)") is true
   - Expected: _has_function_call("x = f1(a)") is true
   - Expected: _has_function_call("x = _f(a)") is true
- upper-case run, trailing underscore, and characters that sort between the identifier ranges
   - Expected: _has_function_call("x = FOO(a)") is true
   - Expected: _has_function_call("x = f_(a)") is true
   - Expected: _has_function_call("x = ~(a)") is false
   - Expected: _has_function_call("x = a@(b)") is false
   - Expected: _has_function_call("x = (a + b)") is false
   - Expected: _has_function_call("(a + b)") is false
   - Expected: _has_function_call("x = a[i]") is false
   - Expected: _has_function_call("# foo(a)") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("lower, upper, digit and underscore before the paren, a grouping paren, a paren at column zero")
expect(_has_function_call("x = foo(a)")).to_equal(true)
expect(_has_function_call("x = Foo(a)")).to_equal(true)
expect(_has_function_call("x = f1(a)")).to_equal(true)
expect(_has_function_call("x = _f(a)")).to_equal(true)
step("upper-case run, trailing underscore, and characters that sort between the identifier ranges")
expect(_has_function_call("x = FOO(a)")).to_equal(true)
expect(_has_function_call("x = f_(a)")).to_equal(true)
expect(_has_function_call("x = ~(a)")).to_equal(false)
expect(_has_function_call("x = a@(b)")).to_equal(false)
expect(_has_function_call("x = (a + b)")).to_equal(false)
expect(_has_function_call("(a + b)")).to_equal(false)
expect(_has_function_call("x = a[i]")).to_equal(false)
expect(_has_function_call("# foo(a)")).to_equal(false)
```

</details>

#### allows push and the scalar math allowlist but rejects a short call near the start

- push, push of an allowed call, max, a two-character call whose offset is below the push width
   - Expected: _has_function_call("out.push(v)") is false
   - Expected: _has_function_call("out.push(abs(v))") is false
   - Expected: _has_function_call("out[i] = max(a[i], b[i])") is false
   - Expected: _has_function_call("f(x)") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("push, push of an allowed call, max, a two-character call whose offset is below the push width")
expect(_has_function_call("out.push(v)")).to_equal(false)
expect(_has_function_call("out.push(abs(v))")).to_equal(false)
expect(_has_function_call("out[i] = max(a[i], b[i])")).to_equal(false)
expect(_has_function_call("f(x)")).to_equal(true)
```

</details>

#### flags return, break and continue only at the start of a statement

- the three keywords, a comment, an ordinary statement
   - Expected: _has_break_return("return x") is true
   - Expected: _has_break_return("break") is true
   - Expected: _has_break_return("continue") is true
   - Expected: _has_break_return("# break") is false
   - Expected: _has_break_return("x = 1") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("the three keywords, a comment, an ordinary statement")
expect(_has_break_return("return x")).to_equal(true)
expect(_has_break_return("break")).to_equal(true)
expect(_has_break_return("continue")).to_equal(true)
expect(_has_break_return("# break")).to_equal(false)
expect(_has_break_return("x = 1")).to_equal(false)
```

</details>

#### flags any mention of the vector types or their helpers

- FixedVec, ScalableVec, fixedvec_ and scalablevec_ prefixes, plain text
   - Expected: _has_simd_already("val v: FixedVec") is true
   - Expected: _has_simd_already("val v: ScalableVec") is true
   - Expected: _has_simd_already("val v = fixedvec_new") is true
   - Expected: _has_simd_already("val v = scalablevec_new") is true
   - Expected: _has_simd_already("val v = 1") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("FixedVec, ScalableVec, fixedvec_ and scalablevec_ prefixes, plain text")
expect(_has_simd_already("val v: FixedVec")).to_equal(true)
expect(_has_simd_already("val v: ScalableVec")).to_equal(true)
expect(_has_simd_already("val v = fixedvec_new")).to_equal(true)
expect(_has_simd_already("val v = scalablevec_new")).to_equal(true)
expect(_has_simd_already("val v = 1")).to_equal(false)
```

</details>

### loop-body safety scan

#### accepts a body that ends at the next dedent or at end of text

- body then a dedented line, body at end of text
   - Expected: _loop_body_is_safe(a, 0, 0) is true
   - Expected: _loop_body_is_safe(b, 0, 0) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("body then a dedented line, body at end of text")
val a = iter_code_lines("for i in 0..n:\n    out[i] = a[i]\nx = 1\n")
expect(_loop_body_is_safe(a, 0, 0)).to_equal(true)
val b = iter_code_lines("for i in 0..n:\n    out[i] = a[i]")
expect(_loop_body_is_safe(b, 0, 0)).to_equal(true)
```

</details>

#### skips blank lines and comments inside the body and still finds an unsafe line after them

- blank line, comment line, then print
   - Expected: _loop_body_is_safe(a, 0, 0) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("blank line, comment line, then print")
val a = iter_code_lines("for i in 0..n:\n\n    # note\n    print(i)\n")
expect(_loop_body_is_safe(a, 0, 0)).to_equal(false)
```

</details>

#### measures body indentation with tabs

- tab-indented safe body, tab-indented unsafe body
   - Expected: _loop_body_is_safe(a, 0, 0) is true
   - Expected: _loop_body_is_safe(b, 0, 0) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("tab-indented safe body, tab-indented unsafe body")
val a = iter_code_lines("for i in 0..n:\n\tout[i] = a[i]\nx = 1\n")
expect(_loop_body_is_safe(a, 0, 0)).to_equal(true)
val b = iter_code_lines("for i in 0..n:\n\tprint(i)\n")
expect(_loop_body_is_safe(b, 0, 0)).to_equal(false)
```

</details>

#### rejects each unsafe family in turn

- I/O, runtime call, early exit, vector type already used, ordinary call
   - Expected: _loop_body_is_safe(iter_code_lines(src), 0, 0) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("I/O, runtime call, early exit, vector type already used, ordinary call")
for bad in ["print(i)", "rt_x(i)", "break", "val v: FixedVec", "foo(i)"]:
    val src = "for i in 0..n:\n    " + bad + "\n"
    expect(_loop_body_is_safe(iter_code_lines(src), 0, 0)).to_equal(false)
```

</details>

### L-SIMD-001 element-wise add

<details>
<summary>Advanced: fires on for and while loops and chooses the fix by bound kind</summary>

#### fires on for and while loops and chooses the fix by bound kind

- literal bound, runtime bound, while loop
   - Expected: stamp(lit) equals `["L-SIMD-001@1"]`
   - Expected: lit[0].fix equals `val out = fixedvec_from_slice(a).add(fixedvec_from_slice(b)).to_array()`
   - Expected: stamp(wh) equals `["L-SIMD-001@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("literal bound, runtime bound, while loop")
val lit = lint_simd_elementwise_add("for i in 0..8:\n    out[i] = a[i] + b[i]\n", "t.spl")
expect(stamp(lit)).to_equal(["L-SIMD-001@1"])
expect(lit[0].fix).to_equal("val out = fixedvec_from_slice(a).add(fixedvec_from_slice(b)).to_array()")
val dyn = lint_simd_elementwise_add("for i in 0..n:\n    out[i] = a[i] + b[i]\n", "t.spl")
expect(dyn[0].fix).to_contain("ScalableVec variant")
val wh = lint_simd_elementwise_add("while i < n:\n    out[i] = a[i] + b[i]\n    i = i + 1\n", "t.spl")
expect(stamp(wh)).to_equal(["L-SIMD-001@1"])
```

</details>


</details>

#### names the destination from the text before the index and falls back to out

- named destination, destination with no name before the bracket


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("named destination, destination with no name before the bracket")
val named = lint_simd_elementwise_add("for i in 0..n:\n    dst[i] = a[i] + b[i]\n", "t.spl")
expect(named[0].fix).to_start_with("val dst = ")
val bare = lint_simd_elementwise_add("for i in 0..n:\n    [i] = a[i] + b[i]\n", "t.spl")
expect(bare[0].fix).to_start_with("val out = ")
```

</details>

#### stays quiet on near-misses

- comment header, non-range loop, last line is the header, wrong operator, mixed operators, unsafe body
   - Expected: stamp(lint_simd_elementwise_add("# for i in 0..n:\n    out[i] = a[i] + b[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_add("for x in xs:\n    out[i] = a[i] + b[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_add("for i in 0..n:", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_add("for i in 0..n:\n    x = a[i] + b[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_add("for i in 0..n:\n    out[i] = a[i] - b[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_add("for i in 0..n:\n    out[i] = a[i] + b[i] - 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_add("for i in 0..n:\n    out[i] = a[i] + b[i] * 2\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_add("for i in 0..n:\n    out[i] = a[i] + b[i] / 2\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_add("for i in 0..n:\n    out[i] = a[i] + b[i]\n    print(i)\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("comment header, non-range loop, last line is the header, wrong operator, mixed operators, unsafe body")
expect(stamp(lint_simd_elementwise_add("# for i in 0..n:\n    out[i] = a[i] + b[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_add("for x in xs:\n    out[i] = a[i] + b[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_add("for i in 0..n:", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_add("for i in 0..n:\n    x = a[i] + b[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_add("for i in 0..n:\n    out[i] = a[i] - b[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_add("for i in 0..n:\n    out[i] = a[i] + b[i] - 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_add("for i in 0..n:\n    out[i] = a[i] + b[i] * 2\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_add("for i in 0..n:\n    out[i] = a[i] + b[i] / 2\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_add("for i in 0..n:\n    out[i] = a[i] + b[i]\n    print(i)\n", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-002 reduce sum

#### fires after an integer or float accumulator and names the array

- typed integer accumulator, untyped float accumulator, tight spacing, reversed operands
   - Expected: stamp(a) equals `["L-SIMD-002@2"]`
   - Expected: a[0].fix equals `val s = fixedvec_from_slice(data).reduce_sum()`
   - Expected: stamp(f) equals `["L-SIMD-002@2"]`
   - Expected: stamp(tight) equals `["L-SIMD-002@2"]`
   - Expected: stamp(rev) equals `["L-SIMD-002@2"]`
   - Expected: rev[0].fix equals `val s = fixedvec_from_slice(a).reduce_sum()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("typed integer accumulator, untyped float accumulator, tight spacing, reversed operands")
val a = lint_simd_reduce_sum("var s: i64 = 0\nfor i in 0..n:\n    s = s + data[i]\n", "t.spl")
expect(stamp(a)).to_equal(["L-SIMD-002@2"])
expect(a[0].fix).to_equal("val s = fixedvec_from_slice(data).reduce_sum()")
val f = lint_simd_reduce_sum("var s = 0.0\nfor i in 0..n:\n    s = s + a[i]\n", "t.spl")
expect(stamp(f)).to_equal(["L-SIMD-002@2"])
val tight = lint_simd_reduce_sum("var s = 0\nfor i in 0..n:\n    s = s+a[i]\n", "t.spl")
expect(stamp(tight)).to_equal(["L-SIMD-002@2"])
val rev = lint_simd_reduce_sum("var s = 0\nwhile i < n:\n    s = a[i] + s\n    i = i + 1\n", "t.spl")
expect(stamp(rev)).to_equal(["L-SIMD-002@2"])
expect(rev[0].fix).to_equal("val s = fixedvec_from_slice(a).reduce_sum()")
```

</details>

#### falls back to a when the array name cannot be read

- operand that starts with the index bracket
   - Expected: w[0].fix equals `val s = fixedvec_from_slice(a).reduce_sum()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("operand that starts with the index bracket")
val w = lint_simd_reduce_sum("var s = 0\nfor i in 0..n:\n    s = s + [i]\n", "t.spl")
expect(w[0].fix).to_equal("val s = fixedvec_from_slice(a).reduce_sum()")
```

</details>

#### stays quiet on near-misses

- no accumulator, accumulator not zero, other variable updated, non-sum update, unsafe body, header is last line
   - Expected: stamp(lint_simd_reduce_sum("for i in 0..n:\n    s = s + a[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_reduce_sum("var s = 5\nfor i in 0..n:\n    s = s + a[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_reduce_sum("var s = 0\nfor i in 0..n:\n    t = t + a[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_reduce_sum("var s = 0\nfor i in 0..n:\n    s = a[i] * 2\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_reduce_sum("var s = 0\nfor i in 0..n:\n    s = s + a[i]\n    print(s)\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_reduce_sum("var s = 0\nfor i in 0..n:", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_reduce_sum("var s = 0\n# for i in 0..n:\n    s = s + a[i]\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("no accumulator, accumulator not zero, other variable updated, non-sum update, unsafe body, header is last line")
expect(stamp(lint_simd_reduce_sum("for i in 0..n:\n    s = s + a[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_reduce_sum("var s = 5\nfor i in 0..n:\n    s = s + a[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_reduce_sum("var s = 0\nfor i in 0..n:\n    t = t + a[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_reduce_sum("var s = 0\nfor i in 0..n:\n    s = a[i] * 2\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_reduce_sum("var s = 0\nfor i in 0..n:\n    s = s + a[i]\n    print(s)\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_reduce_sum("var s = 0\nfor i in 0..n:", "t.spl"))).to_equal([])
expect(stamp(lint_simd_reduce_sum("var s = 0\n# for i in 0..n:\n    s = s + a[i]\n", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-003 xor loop

#### fires on array-array and scalar-array XOR with different fixes

- a[i] ^ b[i], key ^ a[i]
   - Expected: stamp(aa) equals `["L-SIMD-003@1"]`
   - Expected: stamp(sc) equals `["L-SIMD-003@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("a[i] ^ b[i], key ^ a[i]")
val aa = lint_simd_xor_loop("for i in 0..n:\n    out[i] = a[i] ^ b[i]\n", "t.spl")
expect(stamp(aa)).to_equal(["L-SIMD-003@1"])
expect(aa[0].fix).to_contain(".xor(fixedvec_from_slice(b))")
val sc = lint_simd_xor_loop("for i in 0..n:\n    out[i] = key ^ a[i]\n", "t.spl")
expect(stamp(sc)).to_equal(["L-SIMD-003@1"])
expect(sc[0].fix).to_contain("key_vec")
```

</details>

#### stays quiet on near-misses

- no assignment, other operator, no operator, unsafe body
   - Expected: stamp(lint_simd_xor_loop("for i in 0..n:\n    x = a[i] ^ b[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_xor_loop("for i in 0..n:\n    out[i] = a[i] & b[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_xor_loop("for i in 0..n:\n    out[i] = a[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_xor_loop("for i in 0..n:\n    out[i] = a[i] ^ b[i]\n    break\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("no assignment, other operator, no operator, unsafe body")
expect(stamp(lint_simd_xor_loop("for i in 0..n:\n    x = a[i] ^ b[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_xor_loop("for i in 0..n:\n    out[i] = a[i] & b[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_xor_loop("for i in 0..n:\n    out[i] = a[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_xor_loop("for i in 0..n:\n    out[i] = a[i] ^ b[i]\n    break\n", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-004 element-wise max

#### fires on a max call and on the ternary form

- max call, ternary with >
   - Expected: stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = max(a[i], b[i])\n", "t.spl")) equals `["L-SIMD-004@1"]`
   - Expected: stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = if a[i] > b[i]: a[i] else: b[i]\n", "t.spl")) equals `["L-SIMD-004@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("max call, ternary with >")
expect(stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = max(a[i], b[i])\n", "t.spl"))).to_equal(["L-SIMD-004@1"])
expect(stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = if a[i] > b[i]: a[i] else: b[i]\n", "t.spl"))).to_equal(["L-SIMD-004@1"])
```

</details>

#### stays quiet on near-misses

- max with trailing arithmetic, ternary with no comparison on the index, other call, unsafe body
   - Expected: stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = max(a[i], b[i]) + 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = if flag: a[i] else: b[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = a[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = max(a[i], b[i])\n    print(i)\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("max with trailing arithmetic, ternary with no comparison on the index, other call, unsafe body")
expect(stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = max(a[i], b[i]) + 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = if flag: a[i] else: b[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = a[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_max("for i in 0..n:\n    out[i] = max(a[i], b[i])\n    print(i)\n", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-005 constant shift

#### reads the shift amount up to a space or closing parenthesis

- amount at end of line, amount before a parenthesis, amount before a space
   - Expected: stamp(e) equals `["L-SIMD-005@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("amount at end of line, amount before a parenthesis, amount before a space")
val e = lint_simd_const_shr_loop("for i in 0..n:\n    out[i] = a[i] >> 3\n", "t.spl")
expect(stamp(e)).to_equal(["L-SIMD-005@1"])
expect(e[0].message).to_contain("right-shift by 3 over n")
val p = lint_simd_const_shr_loop("for i in 0..n:\n    out[i] = (a[i] >> 2)\n", "t.spl")
expect(p[0].fix).to_contain("shr_logical(2)")
val s = lint_simd_const_shr_loop("for i in 0..n:\n    out[i] = a[i] >> 4 & 255\n", "t.spl")
expect(s[0].fix).to_contain("shr_logical(4)")
```

</details>

#### stays quiet on near-misses

- left shift, no assignment, unsafe body
   - Expected: stamp(lint_simd_const_shr_loop("for i in 0..n:\n    out[i] = a[i] << 3\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_const_shr_loop("for i in 0..n:\n    x = a[i] >> 3\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_const_shr_loop("for i in 0..n:\n    out[i] = a[i] >> 3\n    print(i)\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("left shift, no assignment, unsafe body")
expect(stamp(lint_simd_const_shr_loop("for i in 0..n:\n    out[i] = a[i] << 3\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_const_shr_loop("for i in 0..n:\n    x = a[i] >> 3\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_const_shr_loop("for i in 0..n:\n    out[i] = a[i] >> 3\n    print(i)\n", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-006 memcpy loop

#### fires on a plain copy and names both arrays

- named copy, unnamed destination, unnamed source
   - Expected: stamp(a) equals `["L-SIMD-006@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("named copy, unnamed destination, unnamed source")
val a = lint_simd_memcpy_loop("for i in 0..n:\n    dst[i] = src[i]\n", "t.spl")
expect(stamp(a)).to_equal(["L-SIMD-006@1"])
expect(a[0].fix).to_contain("val dst = fixedvec_from_slice(src).to_array()")
val d = lint_simd_memcpy_loop("for i in 0..n:\n    [i] = src[i]\n", "t.spl")
expect(d[0].fix).to_contain("val out = fixedvec_from_slice(src)")
val s = lint_simd_memcpy_loop("for i in 0..n:\n    dst[i] = [i]\n", "t.spl")
expect(s[0].fix).to_contain("fixedvec_from_slice(src)")
```

</details>

<details>
<summary>Advanced: stays quiet when the loop is not a pure copy</summary>

#### stays quiet when the loop is not a pure copy

- no destination index, no source index, each arithmetic operator, unsafe body
   - Expected: stamp(lint_simd_memcpy_loop("for i in 0..n:\n    x = y[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_memcpy_loop("for i in 0..n:\n    out[i] = 0\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_memcpy_loop(src, "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_memcpy_loop("for i in 0..n:\n    out[i] = src[i]\n    print(i)\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("no destination index, no source index, each arithmetic operator, unsafe body")
expect(stamp(lint_simd_memcpy_loop("for i in 0..n:\n    x = y[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_memcpy_loop("for i in 0..n:\n    out[i] = 0\n", "t.spl"))).to_equal([])
for op in ["+", "-", "*", "/", "^", ">>", "<<"]:
    val src = "for i in 0..n:\n    out[i] = src[i] " + op + " 1\n"
    expect(stamp(lint_simd_memcpy_loop(src, "t.spl"))).to_equal([])
expect(stamp(lint_simd_memcpy_loop("for i in 0..n:\n    out[i] = src[i]\n    print(i)\n", "t.spl"))).to_equal([])
```

</details>


</details>

### L-SIMD-007 byte mismatch scan

#### fires when the break is on the same line

- colon break, bare trailing break
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]: break\n", "t.spl")) equals `["L-SIMD-007@1"]`
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i] break\n", "t.spl")) equals `["L-SIMD-007@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("colon break, bare trailing break")
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]: break\n", "t.spl"))).to_equal(["L-SIMD-007@1"])
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i] break\n", "t.spl"))).to_equal(["L-SIMD-007@1"])
```

</details>

#### fires when the break sits on its own line and the rest of the body is safe

- break on the following line, with and without a trailing safe statement
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]:\n        break\n", "t.spl")) equals `["L-SIMD-007@1"]`
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]:\n        break\n    x = 1\n", "t.spl")) equals `["L-SIMD-007@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("break on the following line, with and without a trailing safe statement")
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]:\n        break\n", "t.spl"))).to_equal(["L-SIMD-007@1"])
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]:\n        break\n    x = 1\n", "t.spl"))).to_equal(["L-SIMD-007@1"])
```

</details>

#### stays quiet on a next-line break when the if line or the rest of the body is unsafe

- call in the if line, print after the break, no break on the next line
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != f(b[i]):\n        break\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]:\n        break\n    print(i)\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]:\n        x = 1\n", "t.spl")) equals `[]`
- one-line if followed by an unconditional break at body level
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]: x = 1\n    break\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("call in the if line, print after the break, no break on the next line")
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != f(b[i]):\n        break\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]:\n        break\n    print(i)\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]:\n        x = 1\n", "t.spl"))).to_equal([])
step("one-line if followed by an unconditional break at body level")
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]: x = 1\n    break\n", "t.spl"))).to_equal([])
```

</details>

#### stays quiet on near-misses

- no break, comparison with ==, not an if, header is last line, next line missing
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]: x = 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] == b[i]: break\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    x = a[i] != b[i]: break\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]:", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("no break, comparison with ==, not an if, header is last line, next line missing")
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]: x = 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] == b[i]: break\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    x = a[i] != b[i]: break\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_mismatch_scan("for i in 0..n:\n    if a[i] != b[i]:", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-008 ASCII tolower

#### fires on every spelling of the upper-case range

- hex bounds, decimal bounds, compact ternary with decimal, compact ternary with hex
   - Expected: stamp(lint_simd_ascii_tolower("for i in 0..n:\n    if a[i] >= 0x41 and a[i] <= 0x5A:\n", "t.spl")) equals `["L-SIMD-008@1"]`
   - Expected: stamp(lint_simd_ascii_tolower("for i in 0..n:\n    if a[i] >= 65 and a[i] <= 90:\n", "t.spl")) equals `["L-SIMD-008@1"]`
   - Expected: stamp(lint_simd_ascii_tolower("for i in 0..n:\n    out[i] = if a[i] >= 65: a[i] + 32 else: a[i]\n", "t.spl")) equals `["L-SIMD-008@1"]`
   - Expected: stamp(lint_simd_ascii_tolower("for i in 0..n:\n    out[i] = if a[i] >= 0x41: a[i] + 32 else: a[i]\n", "t.spl")) equals `["L-SIMD-008@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("hex bounds, decimal bounds, compact ternary with decimal, compact ternary with hex")
expect(stamp(lint_simd_ascii_tolower("for i in 0..n:\n    if a[i] >= 0x41 and a[i] <= 0x5A:\n", "t.spl"))).to_equal(["L-SIMD-008@1"])
expect(stamp(lint_simd_ascii_tolower("for i in 0..n:\n    if a[i] >= 65 and a[i] <= 90:\n", "t.spl"))).to_equal(["L-SIMD-008@1"])
expect(stamp(lint_simd_ascii_tolower("for i in 0..n:\n    out[i] = if a[i] >= 65: a[i] + 32 else: a[i]\n", "t.spl"))).to_equal(["L-SIMD-008@1"])
expect(stamp(lint_simd_ascii_tolower("for i in 0..n:\n    out[i] = if a[i] >= 0x41: a[i] + 32 else: a[i]\n", "t.spl"))).to_equal(["L-SIMD-008@1"])
```

</details>

#### stays quiet on near-misses

- no lower bound, no upper bound, ternary without the add, plain assignment, unsafe body
   - Expected: stamp(lint_simd_ascii_tolower("for i in 0..n:\n    if a[i] > 3 and a[i] <= 90:\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_tolower("for i in 0..n:\n    if a[i] >= 65 and a[i] < 91:\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_tolower("for i in 0..n:\n    out[i] = if a[i] >= 65: a[i] else: a[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_tolower("for i in 0..n:\n    out[i] = a[i] + 32\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_tolower("for i in 0..n:\n    if a[i] >= 65 and a[i] <= 90:\n        print(i)\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("no lower bound, no upper bound, ternary without the add, plain assignment, unsafe body")
expect(stamp(lint_simd_ascii_tolower("for i in 0..n:\n    if a[i] > 3 and a[i] <= 90:\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_tolower("for i in 0..n:\n    if a[i] >= 65 and a[i] < 91:\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_tolower("for i in 0..n:\n    out[i] = if a[i] >= 65: a[i] else: a[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_tolower("for i in 0..n:\n    out[i] = a[i] + 32\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_tolower("for i in 0..n:\n    if a[i] >= 65 and a[i] <= 90:\n        print(i)\n", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-009 ReLU

#### fires on max against integer or float zero and on the zero-else ternaries

- max with 0, max with 0.0, ternary else 0, ternary else 0.0 with >=, ternary with >
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = max(a[i], 0)\n", "t.spl")) equals `["L-SIMD-009@1"]`
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = max(a[i], 0.0)\n", "t.spl")) equals `["L-SIMD-009@1"]`
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] >= 0: a[i] else: 0\n", "t.spl")) equals `["L-SIMD-009@1"]`
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] >= 0: a[i] else: 0.0\n", "t.spl")) equals `["L-SIMD-009@1"]`
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] > 0: a[i] else: 0\n", "t.spl")) equals `["L-SIMD-009@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("max with 0, max with 0.0, ternary else 0, ternary else 0.0 with >=, ternary with >")
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = max(a[i], 0)\n", "t.spl"))).to_equal(["L-SIMD-009@1"])
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = max(a[i], 0.0)\n", "t.spl"))).to_equal(["L-SIMD-009@1"])
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] >= 0: a[i] else: 0\n", "t.spl"))).to_equal(["L-SIMD-009@1"])
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] >= 0: a[i] else: 0.0\n", "t.spl"))).to_equal(["L-SIMD-009@1"])
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] > 0: a[i] else: 0\n", "t.spl"))).to_equal(["L-SIMD-009@1"])
```

</details>

#### stays quiet on near-misses

- max against a non-zero, ternary against a negative bound, plain copy, unsafe body
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = max(a[i], 1)\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] < 0: 1 else: 2\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = a[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = max(a[i], 0)\n    print(i)\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("max against a non-zero, ternary against a negative bound, plain copy, unsafe body")
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = max(a[i], 1)\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] < 0: 1 else: 2\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = a[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = max(a[i], 0)\n    print(i)\n", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-010 histogram

<details>
<summary>Advanced: fires on the increment and the rewritten-sum forms and only on for loops</summary>

#### fires on the increment and the rewritten-sum forms and only on for loops

- += 1, = x + 1, index bracket at column zero, while loop
   - Expected: stamp(lint_simd_histogram("for i in 0..n:\n    hist[a[i]] += 1\n", "t.spl")) equals `["L-SIMD-010@1"]`
   - Expected: stamp(lint_simd_histogram("for i in 0..n:\n    hist[a[i]] = hist[a[i]] + 1\n", "t.spl")) equals `["L-SIMD-010@1"]`
   - Expected: stamp(lint_simd_histogram("for i in 0..n:\n    [a[i]] += 1\n", "t.spl")) equals `["L-SIMD-010@1"]`
   - Expected: stamp(lint_simd_histogram("while i < n:\n    hist[a[i]] += 1\n    i = i + 1\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("+= 1, = x + 1, index bracket at column zero, while loop")
expect(stamp(lint_simd_histogram("for i in 0..n:\n    hist[a[i]] += 1\n", "t.spl"))).to_equal(["L-SIMD-010@1"])
expect(stamp(lint_simd_histogram("for i in 0..n:\n    hist[a[i]] = hist[a[i]] + 1\n", "t.spl"))).to_equal(["L-SIMD-010@1"])
expect(stamp(lint_simd_histogram("for i in 0..n:\n    [a[i]] += 1\n", "t.spl"))).to_equal(["L-SIMD-010@1"])
expect(stamp(lint_simd_histogram("while i < n:\n    hist[a[i]] += 1\n    i = i + 1\n", "t.spl"))).to_equal([])
```

</details>


</details>

#### stays quiet on near-misses

- a call before the bracket, a non-unit increment, assignment that is not a sum, unrelated body, unsafe body
   - Expected: stamp(lint_simd_histogram("for i in 0..n:\n    h(x)[a[i]] += 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_histogram("for i in 0..n:\n    hist[a[i]] += w\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_histogram("for i in 0..n:\n    hist[a[i]] = 5\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_histogram("for i in 0..n:\n    x = 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_histogram("for i in 0..n:\n    hist[a[i]] += 1\n    print(i)\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("a call before the bracket, a non-unit increment, assignment that is not a sum, unrelated body, unsafe body")
expect(stamp(lint_simd_histogram("for i in 0..n:\n    h(x)[a[i]] += 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_histogram("for i in 0..n:\n    hist[a[i]] += w\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_histogram("for i in 0..n:\n    hist[a[i]] = 5\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_histogram("for i in 0..n:\n    x = 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_histogram("for i in 0..n:\n    hist[a[i]] += 1\n    print(i)\n", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-011 key XOR

#### fires on a modulo-indexed key with or without a space after the bracket

- [i % k], [ i % k]
   - Expected: stamp(lint_simd_key_xor("for i in 0..n:\n    out[i] = a[i] ^ key[i % klen]\n", "t.spl")) equals `["L-SIMD-011@1"]`
   - Expected: stamp(lint_simd_key_xor("for i in 0..n:\n    out[i] = a[i] ^ key[ i % klen]\n", "t.spl")) equals `["L-SIMD-011@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("[i % k], [ i % k]")
expect(stamp(lint_simd_key_xor("for i in 0..n:\n    out[i] = a[i] ^ key[i % klen]\n", "t.spl"))).to_equal(["L-SIMD-011@1"])
expect(stamp(lint_simd_key_xor("for i in 0..n:\n    out[i] = a[i] ^ key[ i % klen]\n", "t.spl"))).to_equal(["L-SIMD-011@1"])
```

</details>

#### stays quiet on near-misses

- no assignment, no xor, no modulo, while loop, unsafe body
   - Expected: stamp(lint_simd_key_xor("for i in 0..n:\n    x = a ^ key[i % 3]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_key_xor("for i in 0..n:\n    out[i] = key[i % 3]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_key_xor("for i in 0..n:\n    out[i] = a[i] ^ b[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_key_xor("while i < n:\n    out[i] = a[i] ^ key[i % 3]\n    i = i + 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_key_xor("for i in 0..n:\n    out[i] = a[i] ^ key[i % 3]\n    print(i)\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("no assignment, no xor, no modulo, while loop, unsafe body")
expect(stamp(lint_simd_key_xor("for i in 0..n:\n    x = a ^ key[i % 3]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_key_xor("for i in 0..n:\n    out[i] = key[i % 3]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_key_xor("for i in 0..n:\n    out[i] = a[i] ^ b[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_key_xor("while i < n:\n    out[i] = a[i] ^ key[i % 3]\n    i = i + 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_key_xor("for i in 0..n:\n    out[i] = a[i] ^ key[i % 3]\n    print(i)\n", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-012 ASCII validation

#### fires on every high-bit spelling with an exit on the same line

- >= 0x80, >= 128, > 0x7F, > 127
   - Expected: stamp(lint_simd_ascii_validate(src, "t.spl")) equals `["L-SIMD-012@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step(">= 0x80, >= 128, > 0x7F, > 127")
for bound in [">= 0x80", ">= 128", "> 0x7F", "> 127"]:
    val src = "while i < n:\n    if b[i] " + bound + ": return false\n"
    expect(stamp(lint_simd_ascii_validate(src, "t.spl"))).to_equal(["L-SIMD-012@1"])
```

</details>

#### fires on every spelling of the exit

- return false, return 0, colon break, trailing break
   - Expected: stamp(lint_simd_ascii_validate(src, "t.spl")) equals `["L-SIMD-012@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("return false, return 0, colon break, trailing break")
for ex in [": return false", ": return 0", ": break", " break"]:
    val src = "while i < n:\n    if b[i] >= 128" + ex + "\n"
    expect(stamp(lint_simd_ascii_validate(src, "t.spl"))).to_equal(["L-SIMD-012@1"])
```

</details>

#### fires when the exit is on the next line

- return false, return 0, break
   - Expected: stamp(lint_simd_ascii_validate(src, "t.spl")) equals `["L-SIMD-012@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("return false, return 0, break")
for ex in ["return false", "return 0", "break"]:
    val src = "while i < n:\n    if b[i] >= 128:\n        " + ex + "\n    i = i + 1\n"
    expect(stamp(lint_simd_ascii_validate(src, "t.spl"))).to_equal(["L-SIMD-012@1"])
```

</details>

#### stays quiet on near-misses

- not an if, different comparison, no exit, other next line, header is last line, next line missing
   - Expected: stamp(lint_simd_ascii_validate("while i < n:\n    ok = b[i] >= 128: return false\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_validate("while i < n:\n    if b[i] == 1: return false\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_validate("while i < n:\n    if b[i] >= 128: x = 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_validate("while i < n:\n    if b[i] >= 128:\n        x = 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_validate("while i < n:", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_validate("while i < n:\n    if b[i] >= 128:", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("not an if, different comparison, no exit, other next line, header is last line, next line missing")
expect(stamp(lint_simd_ascii_validate("while i < n:\n    ok = b[i] >= 128: return false\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_validate("while i < n:\n    if b[i] == 1: return false\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_validate("while i < n:\n    if b[i] >= 128: x = 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_validate("while i < n:\n    if b[i] >= 128:\n        x = 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_validate("while i < n:", "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_validate("while i < n:\n    if b[i] >= 128:", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-013 byte counting

#### fires on a counter increment on the next line, the same line, or tight spacing

- next-line increment, tight increment, same-line increment, bare plus-one expression
   - Expected: stamp(lint_simd_byte_count("var c = 0\nwhile i < n:\n    if b[i] == 10:\n        c = c + 1\n    i = i + 1\n", "t.spl")) equals `["L-SIMD-013@2"]`
   - Expected: stamp(lint_simd_byte_count("var c = 0\nwhile i < n:\n    if b[i] == 10:\n        c = c+1\n", "t.spl")) equals `["L-SIMD-013@2"]`
   - Expected: stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    if b[i] == 10: c = c + 1\n", "t.spl")) equals `["L-SIMD-013@2"]`
   - Expected: stamp(lint_simd_byte_count("var count: i64 = 0\nfor i in 0..n:\n    if b[i] == 10: other = count + 1\n", "t.spl")) equals `["L-SIMD-013@2"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("next-line increment, tight increment, same-line increment, bare plus-one expression")
expect(stamp(lint_simd_byte_count("var c = 0\nwhile i < n:\n    if b[i] == 10:\n        c = c + 1\n    i = i + 1\n", "t.spl"))).to_equal(["L-SIMD-013@2"])
expect(stamp(lint_simd_byte_count("var c = 0\nwhile i < n:\n    if b[i] == 10:\n        c = c+1\n", "t.spl"))).to_equal(["L-SIMD-013@2"])
expect(stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    if b[i] == 10: c = c + 1\n", "t.spl"))).to_equal(["L-SIMD-013@2"])
expect(stamp(lint_simd_byte_count("var count: i64 = 0\nfor i in 0..n:\n    if b[i] == 10: other = count + 1\n", "t.spl"))).to_equal(["L-SIMD-013@2"])
```

</details>

#### recognises every byte-test spelling

- ==, !=, & 0x, & 0b, >= 0x, <= 0x
   - Expected: stamp(lint_simd_byte_count(src, "t.spl")) equals `["L-SIMD-013@2"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("==, !=, & 0x, & 0b, >= 0x, <= 0x")
for test in ["== 1", "!= 1", "& 0xC0", "& 0b11", ">= 0x80", "<= 0x7F"]:
    val src = "var c = 0\nfor i in 0..n:\n    if (b[i] " + test + "): c = c + 1\n"
    expect(stamp(lint_simd_byte_count(src, "t.spl"))).to_equal(["L-SIMD-013@2"])
```

</details>

#### stays quiet on near-misses

- no counter, float counter, not an if, no byte test, no increment, increment of another variable, unsafe-free header at end
   - Expected: stamp(lint_simd_byte_count("for i in 0..n:\n    if b[i] == 1: c = c + 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_count("var c = 0.5\nfor i in 0..n:\n    if b[i] == 1: c = c + 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    x = b[i] == 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    if b[i] > 5: c = c + 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    if b[i] == 1:\n        x = 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    if b[i] == 1:", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_count("var c = 0\n# for i in 0..n:\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("no counter, float counter, not an if, no byte test, no increment, increment of another variable, unsafe-free header at end")
expect(stamp(lint_simd_byte_count("for i in 0..n:\n    if b[i] == 1: c = c + 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_count("var c = 0.5\nfor i in 0..n:\n    if b[i] == 1: c = c + 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    x = b[i] == 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    if b[i] > 5: c = c + 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    if b[i] == 1:\n        x = 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    if b[i] == 1:", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_count("var c = 0\n# for i in 0..n:\n", "t.spl"))).to_equal([])
```

</details>

### L-SIMD-014 delimiter scan

#### fires on a push on the same line or the next line

- same-line push, next-line push using the loop variable, while loop
   - Expected: stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] == d: out.push(5)\n", "t.spl")) equals `["L-SIMD-014@1"]`
   - Expected: stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] == d:\n        pos.push(i)\n", "t.spl")) equals `["L-SIMD-014@1"]`
   - Expected: stamp(lint_simd_delimiter_scan("while i < n:\n    if b[i] == d:\n        pos.push(i)\n    i = i + 1\n", "t.spl")) equals `["L-SIMD-014@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("same-line push, next-line push using the loop variable, while loop")
expect(stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] == d: out.push(5)\n", "t.spl"))).to_equal(["L-SIMD-014@1"])
expect(stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] == d:\n        pos.push(i)\n", "t.spl"))).to_equal(["L-SIMD-014@1"])
expect(stamp(lint_simd_delimiter_scan("while i < n:\n    if b[i] == d:\n        pos.push(i)\n    i = i + 1\n", "t.spl"))).to_equal(["L-SIMD-014@1"])
```

</details>

#### stays quiet on near-misses

- push without the loop variable, no push, comparison missing, not an if, header is last line, next line missing
   - Expected: stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] == d:\n        out.push(5)\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] == d:\n        x = 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] > d: out.push(5)\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_delimiter_scan("for i in 0..n:\n    x = b[i] == d: out.push(5)\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_delimiter_scan("for i in 0..n:", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] == d:", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_delimiter_scan("# for i in 0..n:\n    if b[i] == d: out.push(5)\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("push without the loop variable, no push, comparison missing, not an if, header is last line, next line missing")
expect(stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] == d:\n        out.push(5)\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] == d:\n        x = 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] > d: out.push(5)\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_delimiter_scan("for i in 0..n:\n    x = b[i] == d: out.push(5)\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_delimiter_scan("for i in 0..n:", "t.spl"))).to_equal([])
expect(stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if b[i] == d:", "t.spl"))).to_equal([])
expect(stamp(lint_simd_delimiter_scan("# for i in 0..n:\n    if b[i] == d: out.push(5)\n", "t.spl"))).to_equal([])
```

</details>

### composite entry point and warning rendering

#### runs all fourteen rules over one source

- one fixture containing a loop for every rule
   - Expected: codes_seen.len() equals `14`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("one fixture containing a loop for every rule")
val src = "for i in 0..8:\n    out[i] = a[i] + b[i]\n\nvar s = 0\nfor i in 0..n:\n    s = s + a[i]\n\nfor i in 0..n:\n    out[i] = a[i] ^ b[i]\n\nfor i in 0..n:\n    out[i] = max(a[i], b[i])\n\nfor i in 0..n:\n    out[i] = a[i] >> 3\n\nfor i in 0..n:\n    dst[i] = src[i]\n\nfor i in 0..n:\n    if a[i] != b[i]: break\n\nfor i in 0..n:\n    if a[i] >= 65 and a[i] <= 90:\n        pass\n\nfor i in 0..n:\n    out[i] = max(a[i], 0)\n\nfor i in 0..n:\n    hist[a[i]] += 1\n\nfor i in 0..n:\n    out[i] = a[i] ^ key[i % klen]\n\nwhile i < n:\n    if b[i] >= 128: return false\n\nvar c = 0\nwhile i < n:\n    if b[i] == 10:\n        c = c + 1\n\nfor i in 0..n:\n    if b[i] == d: pos.push(5)\n"
val seen = stamp(lint_simd_opportunities(src, "t.spl"))
var codes_seen: [text] = []
for s in seen:
    val code = s.split("@")[0]
    if not codes_seen.contains(code):
        codes_seen.push(code)
expect(codes_seen.len()).to_equal(14)
```

</details>

#### renders a warning in short and long form

- build one warning from a real rule and format it both ways


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("build one warning from a real rule and format it both ways")
val w = lint_simd_elementwise_add("for i in 0..8:\n    out[i] = a[i] + b[i]\n", "x.spl")[0]
expect(w.fmt()).to_start_with("[L-SIMD-001] info: x.spl:1 — scalar element-wise add loop over 8 elements can be SIMDified — ")
expect(w.fmt_with_fix()).to_contain("\n  hint: use FixedVec.add for this fixed-width lane count\n  fix:  val out = ")
```

</details>

### loop-header boundaries shared by every rule

<details>
<summary>Advanced: reports nothing when the loop header is the last line of the text</summary>

#### reports nothing when the loop header is the last line of the text

- each rule that reads a body line is given a header with no body
   - Expected: stamp(lint_simd_xor_loop(h, "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_max(h, "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_const_shr_loop(h, "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_memcpy_loop(h, "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_tolower(h, "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_relu(h, "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_histogram(h, "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_key_xor(h, "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("each rule that reads a body line is given a header with no body")
val h = "for i in 0..n:"
expect(stamp(lint_simd_xor_loop(h, "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_max(h, "t.spl"))).to_equal([])
expect(stamp(lint_simd_const_shr_loop(h, "t.spl"))).to_equal([])
expect(stamp(lint_simd_memcpy_loop(h, "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_tolower(h, "t.spl"))).to_equal([])
expect(stamp(lint_simd_relu(h, "t.spl"))).to_equal([])
expect(stamp(lint_simd_histogram(h, "t.spl"))).to_equal([])
expect(stamp(lint_simd_key_xor(h, "t.spl"))).to_equal([])
```

</details>


</details>

<details>
<summary>Advanced: reports nothing when the loop header is commented out</summary>

#### reports nothing when the loop header is commented out

- a commented header above a body that would otherwise match each rule
   - Expected: stamp(lint_simd_xor_loop(c + "out[i] = a[i] ^ b[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_elementwise_max(c + "out[i] = max(a[i], b[i])\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_const_shr_loop(c + "out[i] = a[i] >> 3\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_memcpy_loop(c + "dst[i] = src[i]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_mismatch_scan(c + "if a[i] != b[i]: break\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_tolower(c + "if a[i] >= 65 and a[i] <= 90:\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_relu(c + "out[i] = max(a[i], 0)\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_histogram(c + "hist[a[i]] += 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_key_xor(c + "out[i] = a[i] ^ key[i % 3]\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_ascii_validate(c + "if b[i] >= 128: return false\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("a commented header above a body that would otherwise match each rule")
val c = "# for i in 0..n:\n    "
expect(stamp(lint_simd_xor_loop(c + "out[i] = a[i] ^ b[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_elementwise_max(c + "out[i] = max(a[i], b[i])\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_const_shr_loop(c + "out[i] = a[i] >> 3\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_memcpy_loop(c + "dst[i] = src[i]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_mismatch_scan(c + "if a[i] != b[i]: break\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_tolower(c + "if a[i] >= 65 and a[i] <= 90:\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_relu(c + "out[i] = max(a[i], 0)\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_histogram(c + "hist[a[i]] += 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_key_xor(c + "out[i] = a[i] ^ key[i % 3]\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_ascii_validate(c + "if b[i] >= 128: return false\n", "t.spl"))).to_equal([])
```

</details>


</details>

#### does not treat a lower bound other than 65 or 0x41 as an upper-case range

- compact ternary that adds 32 above a different bound
   - Expected: stamp(lint_simd_ascii_tolower("for i in 0..n:\n    out[i] = if a[i] >= 70: a[i] + 32 else: a[i]\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("compact ternary that adds 32 above a different bound")
expect(stamp(lint_simd_ascii_tolower("for i in 0..n:\n    out[i] = if a[i] >= 70: a[i] + 32 else: a[i]\n", "t.spl"))).to_equal([])
```

</details>

<details>
<summary>Advanced: needs the loop variable in the compared line and a non-zero-float counter</summary>

#### needs the loop variable in the compared line and a non-zero-float counter

- byte test without the loop index, delimiter test without the loop index, integer counter that is not zero
   - Expected: stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    if x == 1: c = c + 1\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if x == d: out.push(5)\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_byte_count("var c = 5\nfor i in 0..n:\n    if b[i] == 1: c = c + 1\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("byte test without the loop index, delimiter test without the loop index, integer counter that is not zero")
expect(stamp(lint_simd_byte_count("var c = 0\nfor i in 0..n:\n    if x == 1: c = c + 1\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_delimiter_scan("for i in 0..n:\n    if x == d: out.push(5)\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_byte_count("var c = 5\nfor i in 0..n:\n    if b[i] == 1: c = c + 1\n", "t.spl"))).to_equal([])
```

</details>


</details>

### result ordering and the ReLU ternary

#### does not fire on a line that merely ends in else 0.0

- zero-float else without a comparison against the index, and with a negative comparison
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if flag: 1.5 else: 0.0\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] < 0: 1 else: 0.0\n", "t.spl")) equals `[]`
   - Expected: stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] >= 0: a[i] else: 5\n", "t.spl")) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("zero-float else without a comparison against the index, and with a negative comparison")
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if flag: 1.5 else: 0.0\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] < 0: 1 else: 0.0\n", "t.spl"))).to_equal([])
expect(stamp(lint_simd_relu("for i in 0..n:\n    out[i] = if a[i] >= 0: a[i] else: 5\n", "t.spl"))).to_equal([])
```

</details>

#### sorts the composite result by line number and keeps rule order on ties

- a copy loop (rule 6) above an add loop (rule 1), then three rules on one line
   - Expected: stamp(lint_simd_opportunities(src, "t.spl")) equals `["L-SIMD-006@1", "L-SIMD-001@3"]`
   - Expected: stamp(lint_simd_opportunities(tie, "t.spl")) equals `["L-SIMD-004@1", "L-SIMD-006@1", "L-SIMD-009@1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SIMD-001
step("a copy loop (rule 6) above an add loop (rule 1), then three rules on one line")
val src = "for i in 0..n:\n    dst[i] = src[i]\nfor i in 0..n:\n    out[i] = a[i] + b[i]\n"
expect(stamp(lint_simd_opportunities(src, "t.spl"))).to_equal(["L-SIMD-006@1", "L-SIMD-001@3"])
val tie = "for i in 0..n:\n    out[i] = max(a[i], 0)\n"
expect(stamp(lint_simd_opportunities(tie, "t.spl"))).to_equal(["L-SIMD-004@1", "L-SIMD-006@1", "L-SIMD-009@1"])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 64 |
| Active scenarios | 64 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/full_pure_simple_simd_bootstrap.md REQ-SIMD-001`
- **Design:** `doc/05_design/compiler/simd/simd_lint_design.md`
- **Research:** `doc/03_plan/compiler/simd_opt/simd_fixed_and_scalable_vectors.md`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SIMD-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `bcdb647450d271a85cab708b021511669a3ba9e172b701163d7f73f8d9f11574`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `bcdb647450d271a85cab708b021511669a3ba9e172b701163d7f73f8d9f11574`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `bcdb647450d271a85cab708b021511669a3ba9e172b701163d7f73f8d9f11574`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **84/100**; effective score: **84/100**; blockers: **0**.

SSpec documentization score: 84/100
source: 01_unit/compiler/lint/simd_opportunity_lint_edges_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/simd_opportunity_lint_edges_spec.md (current)
findings: 8 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/lint/simd_opportunity_lint_edges_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/compiler/lint/simd_opportunity_lint_edges_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/lint/simd_opportunity_lint_edges_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 11 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/lint/simd_opportunity_lint_edges_spec.spl:48:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'finds the first occurrence and reports a miss as minus one' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/lint/simd_opportunity_lint_edges_spec.spl:59:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'accepts for-range headers written with or without a space before the dots' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/lint/simd_opportunity_lint_edges_spec.spl:67:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'accepts while headers only when they compare with a spaced less-than' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/lint/simd_opportunity_lint_edges_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/lint/simd_opportunity_lint_edges_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
