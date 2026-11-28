# cyclomatic_complexity_spec

> Executable definition of the `cyclomatic_complexity` lint rule (CPLX001,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 23 | 23 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# cyclomatic_complexity_spec

Executable definition of the `cyclomatic_complexity` lint rule (CPLX001,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/cyclomatic_complexity_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable definition of the `cyclomatic_complexity` lint rule (CPLX001,
CPLX002) for people who write Simple code and for the lint maintainers. It
states exactly what the two numbers count, so a reported value can be checked
by hand against the source.
## Operator workflow
Run: <seed> run test/01_unit/compiler/lint/cyclomatic_complexity_spec.spl
The rule is off by default. Turn it on with `lint --warn-all` or with a
`cyclomatic_complexity: warn` entry under `lints:` in `simple.sdn`. Set
`SIMPLE_LINT_CYCLOMATIC_MAX` (default 15) or `SIMPLE_LINT_NESTING_MAX`
(default 4) to change a limit. Requirement ids used below, from the owner
decision of 2026-11-28: REQ-CPLX-001 the cyclomatic count, REQ-CPLX-002 the
nesting depth, REQ-CPLX-003 which lines are a function and which text is
code, REQ-CPLX-004 the limits, REQ-CPLX-005 off by default and bounded cost.
## Compatibility and limitations
The rule reads lines; it builds no syntax tree. A function declared inside
another function is counted as part of the outer one. Text inside string
literals, including `{...}` interpolations, is not counted. Single-quoted
text is not treated as a string. The limits come from the environment, not
from `simple.sdn`.
## Verification guidance and troubleshooting
A count that is one too high usually means a keyword inside a string or a
comment was counted, or an identifier that contains a keyword. A count that
is too low usually means a function ended early at a line indented the same
as its declaration. A finding in a default run means the default level is no
longer `allow`.

## Scenarios

### cyclomatic complexity of one function

#### is 1 for a body with no decision

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a function whose body is two plain statements
   - Expected: f.name equals `subject`
   - Expected: f.cyclomatic equals `1)  # oracle: the base path, no decision point`
   - Expected: f.nesting_depth equals `0)  # oracle: no control block is opened`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-001
step("Measure a function whose body is two plain statements")
val f = cx_one(["val n = items.len()", "n + 1"])
expect(f.name).to_equal("subject")
expect(f.cyclomatic).to_equal(1)  # oracle: the base path, no decision point
expect(f.nesting_depth).to_equal(0)  # oracle: no control block is opened
```

</details>

#### adds one for each if, elif, while and for

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a body with one if, one elif, one else, one while and one for
   - Expected: f.cyclomatic equals `5)  # oracle: 1 + if + elif + while + for; else adds nothing`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-001
step("Measure a body with one if, one elif, one else, one while and one for")
val f = cx_one([
    "var t = 0",
    "if flag:",
    "    t = 1",
    "elif t == 0:",
    "    t = 2",
    "else:",
    "    t = 3",
    "while t < 9:",
    "    t = t + 1",
    "for item in items:",
    "    t = t + item",
    "t"
])
expect(f.cyclomatic).to_equal(5)  # oracle: 1 + if + elif + while + for; else adds nothing
```

</details>

#### adds one for each and, or and null-coalescing operator

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure one line that holds and, or and two ?? operators
   - Expected: f.cyclomatic equals `5)  # oracle: 1 + and + or + two ??`
- Measure a line that ends with or, and a line with single question marks
   - Expected: g.cyclomatic equals `2)  # oracle: 1 + the trailing or; one question mark is not ??`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-001
step("Measure one line that holds and, or and two ?? operators")
val f = cx_one(["val ok = (flag and items.len() > 0) or flag", "val n = first ?? second ?? 0", "n"])
expect(f.cyclomatic).to_equal(5)  # oracle: 1 + and + or + two ??
step("Measure a line that ends with or, and a line with single question marks")
val g = cx_one(["val ok = flag or", "    flag", "val m = first?.size", "Maybe(ok)", "~m"])
expect(g.cyclomatic).to_equal(2)  # oracle: 1 + the trailing or; one question mark is not ??
```

</details>

#### adds one for each case arm except the catch-all

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a match with two value arms and a catch-all arm
   - Expected: f.cyclomatic equals `3)  # oracle: 1 + case 0 + case 1; match and case _ add nothing`
   - Expected: f.nesting_depth equals `1)  # oracle: the match is one block, its arms add no level`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-001
step("Measure a match with two value arms and a catch-all arm")
val f = cx_one([
    "match items.len():",
    "    case 0: 0",
    "    case 1:",
    "        1",
    "    case _: 2"
])
expect(f.cyclomatic).to_equal(3)  # oracle: 1 + case 0 + case 1; match and case _ add nothing
expect(f.nesting_depth).to_equal(1)  # oracle: the match is one block, its arms add no level
```

</details>

#### counts the for and the if of a comprehension

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a body that is one filtered comprehension
   - Expected: f.cyclomatic equals `3)  # oracle: 1 + for + if`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-001
step("Measure a body that is one filtered comprehension")
val f = cx_one(["[x * 2 for x in items if x > 0]"])
expect(f.cyclomatic).to_equal(3)  # oracle: 1 + for + if
```

</details>

<details>
<summary>Advanced: adds nothing for loop, return, break and continue</summary>

#### adds nothing for loop, return, break and continue

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure an unconditional loop that returns
   - Expected: f.cyclomatic equals `1)  # oracle: an unconditional loop is not a decision`
   - Expected: f.nesting_depth equals `1)  # oracle: the loop opens one block`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-001
step("Measure an unconditional loop that returns")
val f = cx_one(["loop:", "    return 1"])
expect(f.cyclomatic).to_equal(1)  # oracle: an unconditional loop is not a decision
expect(f.nesting_depth).to_equal(1)  # oracle: the loop opens one block
```

</details>


</details>

### text that is not counted

#### ignores keywords inside strings and after a comment mark

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure lines whose only keywords are in a string, an escaped string and a comment
   - Expected: f.cyclomatic equals `1)  # oracle: every keyword is string or comment text`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-003
step("Measure lines whose only keywords are in a string, an escaped string and a comment")
val f = cx_one([
    "val a = \"if x and y or z\"",
    "val b = \"say \\\"if\\\" for me\"  # while and for",
    "# if flag and flag",
    "a"
])
expect(f.cyclomatic).to_equal(1)  # oracle: every keyword is string or comment text
```

</details>

#### ignores the rest of a line after an unclosed string

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a line with an opening quote and no closing quote
   - Expected: f.cyclomatic equals `1)  # oracle: text after the open quote is string text`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-003
step("Measure a line with an opening quote and no closing quote")
val f = cx_one(["val a = \"if this and that", "a"])
expect(f.cyclomatic).to_equal(1)  # oracle: text after the open quote is string text
```

</details>

#### ignores identifiers that only contain a keyword

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure names such as iffy, order, format, band and if_ready
   - Expected: f.cyclomatic equals `1)  # oracle: no keyword stands as a whole word`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-003
step("Measure names such as iffy, order, format, band and if_ready")
val f = cx_one(["val iffy = order + format + band + android", "val if_ready = iffy", "if_ready"])
expect(f.cyclomatic).to_equal(1)  # oracle: no keyword stands as a whole word
```

</details>

#### ignores docstring lines

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a function whose docstring talks about if and for
   - Expected: measure_function_complexity(src)[0].cyclomatic equals `1)  # oracle: the three inner lines are docstring`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-003
step("Measure a function whose docstring talks about if and for")
val src = [
    "fn documented(n: i64) -> i64:",
    "    \"\"\"",
    "    if n and for each or while",
    "    \"\"\"",
    "    n"
].join("\n")
expect(measure_function_complexity(src)[0].cyclomatic).to_equal(1)  # oracle: the three inner lines are docstring
```

</details>

### which lines start and end a function

#### recognises the declaration forms and skips lines that are not declarations

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a file with pub, static, me, generic and extern forms next to look-alike lines
   - Expected: names equals `["alpha", "beta", "gamma", "delta", "epsilon"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-003
step("Measure a file with pub, static, me, generic and extern forms next to look-alike lines")
val src = [
    "pub fn alpha(n: i64) -> i64:",
    "    n",
    "pub static fn beta<T>(n: T) -> T:",
    "    n",
    "extern fn gamma(n: i64) -> i64",
    "val handler: fn(i64) -> i64 = alpha",
    "fn",
    "fn broken:",
    "fn bare",
    "fn (n)",
    "class Box:",
    "    pub me delta(n: i64):",
    "        self.n = n",
    "    me epsilon(n: i64):",
    "        self.n = n",
    "val tail = 1"
].join("\n")
var names: [text] = []
for f in measure_function_complexity(src):
    names.push(f.name)
expect(names).to_equal(["alpha", "beta", "gamma", "delta", "epsilon"])
```

</details>

#### treats a parameter list over several lines as part of the declaration

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a function whose parameters are indented less than its body
   - Expected: fns.len() equals `1)  # oracle: the closing parenthesis line does not end the function`
   - Expected: fns[0].cyclomatic equals `2)  # oracle: 1 + the one if`
   - Expected: fns[0].line_num equals `1)  # oracle: the declaration starts on line 1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-003
step("Measure a function whose parameters are indented less than its body")
val src = [
    "fn wide(",
    "    first: i64,",
    "    second: i64",
    ") -> i64:",
    "    if first > second:",
    "        return first",
    "    second"
].join("\n")
val fns = measure_function_complexity(src)
expect(fns.len()).to_equal(1)  # oracle: the closing parenthesis line does not end the function
expect(fns[0].cyclomatic).to_equal(2)  # oracle: 1 + the one if
expect(fns[0].line_num).to_equal(1)  # oracle: the declaration starts on line 1
```

</details>

#### counts a decision written on the declaration line

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a function whose body is an if expression on the declaration line
   - Expected: measure_function_complexity(src)[0].cyclomatic equals `2)  # oracle: 1 + the inline if`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-003
step("Measure a function whose body is an if expression on the declaration line")
val src = "fn pick(flag: bool) -> i64: if flag: 1 else: 2"
expect(measure_function_complexity(src)[0].cyclomatic).to_equal(2)  # oracle: 1 + the inline if
```

</details>

#### counts a tab as one indent character

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a function whose body is indented with tabs
   - Expected: fns.len() equals `1)  # oracle: the tab lines are deeper than the declaration`
   - Expected: fns[0].nesting_depth equals `1)  # oracle: the if opens one block`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-003
step("Measure a function whose body is indented with tabs")
val src = ["fn tabbed(flag: bool) -> i64:", "\tif flag:", "\t\treturn 1", "\t0"].join("\n")
val fns = measure_function_complexity(src)
expect(fns.len()).to_equal(1)  # oracle: the tab lines are deeper than the declaration
expect(fns[0].nesting_depth).to_equal(1)  # oracle: the if opens one block
```

</details>

#### counts a nested function into the function that contains it

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a function that declares a helper function in its body
   - Expected: fns.len() equals `1)  # oracle: inner is indented deeper than outer`
   - Expected: fns[0].cyclomatic equals `3)  # oracle: 1 + the if in inner + the for in outer`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-003
step("Measure a function that declares a helper function in its body")
val src = [
    "fn outer(items: [i64]) -> i64:",
    "    fn inner(n: i64) -> i64:",
    "        if n > 0:",
    "            return n",
    "        0",
    "    for item in items:",
    "        inner(item)",
    "    0"
].join("\n")
val fns = measure_function_complexity(src)
expect(fns.len()).to_equal(1)  # oracle: inner is indented deeper than outer
expect(fns[0].cyclomatic).to_equal(3)  # oracle: 1 + the if in inner + the for in outer
```

</details>

### nesting depth of one function

#### is the largest number of control blocks open at one line

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a function that nests for, if, while, if, for, if
   - Expected: fns[0].nesting_depth equals `6)  # oracle: for > if > while > if > for > if`
   - Expected: fns[0].cyclomatic equals `10)  # oracle: 1 + 2 for + 3 if + elif + while + and + or`
   - Expected: fns[1].name equals `plain`
   - Expected: fns[1].nesting_depth equals `0)  # oracle: plain has no control block`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-002
step("Measure a function that nests for, if, while, if, for, if")
val fns = measure_function_complexity(cx_deep_src())
expect(fns[0].nesting_depth).to_equal(6)  # oracle: for > if > while > if > for > if
expect(fns[0].cyclomatic).to_equal(10)  # oracle: 1 + 2 for + 3 if + elif + while + and + or
expect(fns[1].name).to_equal("plain")
expect(fns[1].nesting_depth).to_equal(0)  # oracle: plain has no control block
```

</details>

#### does not grow for elif and else at the level of their if

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure an if, elif, else chain followed by a second if
   - Expected: f.nesting_depth equals `1)  # oracle: each block closes before the next opens`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-002
step("Measure an if, elif, else chain followed by a second if")
val f = cx_one(["if flag:", "    1", "elif flag:", "    2", "else:", "    3", "if flag:", "    4", "0"])
expect(f.nesting_depth).to_equal(1)  # oracle: each block closes before the next opens
```

</details>

#### opens no block for a single-line if

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Measure a body whose only if has its statement on the same line
   - Expected: f.nesting_depth equals `0)  # oracle: the line does not end with a colon`
   - Expected: f.cyclomatic equals `2)  # oracle: 1 + the if`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-002
step("Measure a body whose only if has its statement on the same line")
val f = cx_one(["if flag: return 1", "0"])
expect(f.nesting_depth).to_equal(0)  # oracle: the line does not end with a colon
expect(f.cyclomatic).to_equal(2)  # oracle: 1 + the if
```

</details>

### limits and findings

#### reads a limit from text and keeps the default for anything else

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse an empty value (the unset case), a number, a padded number, a word and zero
   - Expected: complexity_limit_from_text("", 15) equals `15)  # oracle: empty, which is also what an unset variable gives, keeps the d... (full value in folded executable source)`
   - Expected: complexity_limit_from_text("20", 15) equals `20)  # oracle: the number given`
   - Expected: complexity_limit_from_text(" 7 ", 15) equals `7)  # oracle: surrounding spaces are dropped`
   - Expected: complexity_limit_from_text("many", 15) equals `15)  # oracle: not a number`
   - Expected: complexity_limit_from_text("-3", 15) equals `15)  # oracle: a sign is not a digit`
   - Expected: complexity_limit_from_text("0", 15) equals `15)  # oracle: zero is not a usable limit`
   - Expected: CYCLOMATIC_DEFAULT_MAX equals `15)  # oracle: the documented default`
   - Expected: NESTING_DEFAULT_MAX equals `4)  # oracle: the documented default`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-004
step("Parse an empty value (the unset case), a number, a padded number, a word and zero")
expect(complexity_limit_from_text("", 15)).to_equal(15)  # oracle: empty, which is also what an unset variable gives, keeps the default
expect(complexity_limit_from_text("20", 15)).to_equal(20)  # oracle: the number given
expect(complexity_limit_from_text(" 7 ", 15)).to_equal(7)  # oracle: surrounding spaces are dropped
expect(complexity_limit_from_text("many", 15)).to_equal(15)  # oracle: not a number
expect(complexity_limit_from_text("-3", 15)).to_equal(15)  # oracle: a sign is not a digit
expect(complexity_limit_from_text("0", 15)).to_equal(15)  # oracle: zero is not a usable limit
expect(CYCLOMATIC_DEFAULT_MAX).to_equal(15)  # oracle: the documented default
expect(NESTING_DEFAULT_MAX).to_equal(4)  # oracle: the documented default
```

</details>

#### reports a function only when a count is above its limit

- Check the deep fixture at its exact counts, then one below each
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: cx_codes(cx_deep_src(), 10, 6).len() equals `0)  # oracle: 10 and 6 are the fixture's own counts`
   - Expected: cx_codes(cx_deep_src(), 9, 6) equals `["CPLX001"]`
   - Expected: cx_codes(cx_deep_src(), 10, 5) equals `["CPLX002"]`
   - Expected: both[0].message equals `function `classify` has cyclomatic complexity 10 (limit 9)`
   - Expected: both[1].message equals `function `classify` nests control blocks 6 deep (limit 5)`
   - Expected: both[0].line_num equals `1)  # oracle: classify is declared on line 1`
   - Expected: both[0].file_path equals `cx.spl`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-004
step("Check the deep fixture at its exact counts, then one below each")
expect(cx_codes(cx_deep_src(), 10, 6).len()).to_equal(0)  # oracle: 10 and 6 are the fixture's own counts
expect(cx_codes(cx_deep_src(), 9, 6)).to_equal(["CPLX001"])
expect(cx_codes(cx_deep_src(), 10, 5)).to_equal(["CPLX002"])
val both = check_cyclomatic_complexity(cx_deep_src(), "cx.spl", 9, 5)
expect(both[0].message).to_equal("function `classify` has cyclomatic complexity 10 (limit 9)")
expect(both[1].message).to_equal("function `classify` nests control blocks 6 deep (limit 5)")
expect(both[0].line_num).to_equal(1)  # oracle: classify is declared on line 1
expect(both[0].file_path).to_equal("cx.spl")
```

</details>

### the lint rule

#### emits warnings in the style category under the rule name

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run the rule function with explicit limits, then through the rule entry with default limits
   - Expected: found.len() equals `2)  # oracle: one function is above both limits`
   - Expected: found[0].level == StaticLintLevel.Warn is true
   - Expected: found[0].category == StaticLintCategory.Style is true
   - Expected: rule.id() equals `cyclomatic_complexity`
   - Expected: by_default.len() equals `1)  # oracle: 10 is under the default 15, 6 is over the default 4`
   - Expected: by_default[0].code equals `CPLX002`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-004
step("Run the rule function with explicit limits, then through the rule entry with default limits")
val unit = LintUnit("cx.spl", cx_deep_src())
val found = cyclomatic_complexity_findings(unit, 9, 5)
expect(found.len()).to_equal(2)  # oracle: one function is above both limits
expect(found[0].level == StaticLintLevel.Warn).to_equal(true)
expect(found[0].category == StaticLintCategory.Style).to_equal(true)
val rule = cyclomatic_complexity_lint_rule()
expect(rule.id()).to_equal("cyclomatic_complexity")
val by_default = rule.check(LintParamsV1.defaults(), unit)
expect(by_default.len()).to_equal(1)  # oracle: 10 is under the default 15, 6 is over the default 4
expect(by_default[0].code).to_equal("CPLX002")
```

</details>

#### is off by default and runs when its level is raised

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Lint the deep fixture with a default configuration
   - Expected: quiet.config.get_level("cyclomatic_complexity") == LintLevel.Allow is true
   - Expected: quiet_codes.len() equals `0)  # oracle: an allow-level rule is not run`
- Raise the rule to warn and lint again
   - Expected: loud_codes equals `["CPLX002"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-005
step("Lint the deep fixture with a default configuration")
val quiet = Linter.new(false)
var quiet_codes: [text] = []
for r in lint_cli_source(quiet, "cx.spl", cx_deep_src()):
    if r.lint.code.starts_with("CPLX"):
        quiet_codes.push(r.lint.code)
expect(quiet.config.get_level("cyclomatic_complexity") == LintLevel.Allow).to_equal(true)
expect(quiet_codes.len()).to_equal(0)  # oracle: an allow-level rule is not run
step("Raise the rule to warn and lint again")
val loud = Linter.new(false)
loud.config.set_level("cyclomatic_complexity", LintLevel.Warn)
var loud_codes: [text] = []
for r in lint_cli_source(loud, "cx.spl", cx_deep_src()):
    if r.lint.code.starts_with("CPLX"):
        loud_codes.push(r.lint.code)
expect(loud_codes).to_equal(["CPLX002"])
```

</details>

#### maps both codes to the rule name and sits in the low cost tier

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Look up the two codes and the rule's cost tier
   - Expected: map_lint_code_to_config_name("CPLX001") equals `cyclomatic_complexity`
   - Expected: map_lint_code_to_config_name("CPLX002") equals `cyclomatic_complexity`
   - Expected: lint_rule_cost_tier("cyclomatic_complexity") == LintCostTier.Low is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CPLX-005
step("Look up the two codes and the rule's cost tier")
expect(map_lint_code_to_config_name("CPLX001")).to_equal("cyclomatic_complexity")
expect(map_lint_code_to_config_name("CPLX002")).to_equal("cyclomatic_complexity")
expect(lint_rule_cost_tier("cyclomatic_complexity") == LintCostTier.Low).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 23 |
| Active scenarios | 23 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-CPLX-001`
- `REQ-CPLX-002`
- `REQ-CPLX-003`
- `REQ-CPLX-004`
- `REQ-CPLX-005`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `b0715f9f022d6ae73171582c768260b71c38a07b1096c0c6682e6e5277117e5b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `b0715f9f022d6ae73171582c768260b71c38a07b1096c0c6682e6e5277117e5b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `b0715f9f022d6ae73171582c768260b71c38a07b1096c0c6682e6e5277117e5b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/lint/cyclomatic_complexity_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/cyclomatic_complexity_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/lint/cyclomatic_complexity_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
