# collection_patterns_lint_spec

> Executable specification of the collection-efficiency lint

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 51 | 51 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_patterns_lint_spec

Executable specification of the collection-efficiency lint

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/collection_patterns_lint_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the collection-efficiency lint
(`src/compiler/35.semantics/lint/collection_patterns.spl`, codes COLL001-COLL008
and COLL019) for compiler-tooling maintainers. Scope: which source shapes each
code reports, which look-alike shapes it must stay silent on, that a statement
nested below the loop header in an if / elif / else branch is still loop work,
and the AST facts each detector relies on. Out of scope: how the CLI maps a
finding to a line and a level (that is `entry_and_fixes.spl`), and the typed
collection planner that will replace this AST fallback.
## Operator workflow
Run: `<seed> test test/01_unit/compiler/semantics/collection_patterns_lint_spec.spl`.
Most scenarios parse a short fixture with the real parser, run
`check_collection_patterns` over the module declarations and assert the number
of findings for one code. Exact counts are used, not presence, so a statement
reported twice is a failure. The "detector contracts" group calls the shape
matchers directly on hand-built AST nodes, for inputs the parser never emits
(a missing child, an expression-level loop).
## Compatibility and limitations
The lint runs on the parsed arena AST before type inference. Receiver type,
effects and aliasing are unresolved; the CLI attaches that uncertainty to
every COLL finding and caps it at warning level. Text evidence for COLL006 and
dict evidence for COLL019 are syntactic only (an annotation or an
initializer). The parser builds `name = value` as a statement assignment
(target in the statement expression, value in its body) and every other
assignment as an expression statement; both forms are exercised.
## Verification guidance and troubleshooting
A failure names one contract: the loop walker missed a statement (count 0 on a
positive fixture), reported it twice (count 2), or a look-alike shape fired
(count above 0 on a negative fixture). For the detector-contract group a
failure means a matcher accepted a node it must reject, or the reverse.

## Scenarios

### Collection patterns lint

#### COLL001 array concat in a loop

<details>
<summary>Advanced: reports arr = arr + [x] in a while loop</summary>

#### reports arr = arr + [x] in a while loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a while loop that rebuilds the array on every step
   - Expected: n equals `1)  # oracle: one concat statement in the loop`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a while loop that rebuilds the array on every step")
val n = count_of("COLL001", ["fn process():", "    var items = []", "    var i = 0", "    while i < 10:", "        items = items + [i]", "        i = i + 1"])
expect(n).to_equal(1)  # oracle: one concat statement in the loop
```

</details>


</details>

<details>
<summary>Advanced: reports arr = arr + [x] in a for loop</summary>

#### reports arr = arr + [x] in a for loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a for loop that rebuilds the array on every item
   - Expected: count_of("COLL001", ["fn build():", "    var result = []", "    for x in 0..10:", "        result = result + [x]"]) equals `1)  # oracle: one concat statement`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a for loop that rebuilds the array on every item")
expect(count_of("COLL001", ["fn build():", "    var result = []", "    for x in 0..10:", "        result = result + [x]"])).to_equal(1)  # oracle: one concat statement
```

</details>


</details>

#### reports the compound form arr += [x]

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop that appends with a compound assignment
   - Expected: count_of("COLL001", ["fn build(xs: [i64]):", "    var out = []", "    for x in xs:", "        out += [x]"]) equals `1)  # oracle: += with an array literal copies too`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop that appends with a compound assignment")
expect(count_of("COLL001", ["fn build(xs: [i64]):", "    var out = []", "    for x in xs:", "        out += [x]"])).to_equal(1)  # oracle: += with an array literal copies too
```

</details>

#### reports a per-iteration re-declaration var acc = acc + [x]

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop that shadows the accumulator with its own concat
   - Expected: count_of("COLL001", ["fn build(xs: [i64]):", "    for x in xs:", "        var acc = acc + [x]"]) equals `1)  # oracle: the declaration form is the same copy`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop that shadows the accumulator with its own concat")
expect(count_of("COLL001", ["fn build(xs: [i64]):", "    for x in xs:", "        var acc = acc + [x]"])).to_equal(1)  # oracle: the declaration form is the same copy
```

</details>

<details>
<summary>Advanced: stays silent on the same concat outside any loop</summary>

#### stays silent on the same concat outside any loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a single concat with no enclosing loop
   - Expected: count_of("COLL001", ["fn once():", "    var items = []", "    items = items + [1]"]) equals `0)  # oracle: a one-off concat is not O(n^2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a single concat with no enclosing loop")
expect(count_of("COLL001", ["fn once():", "    var items = []", "    items = items + [1]"])).to_equal(0)  # oracle: a one-off concat is not O(n^2)
```

</details>


</details>

#### stays silent when the concat builds a different variable

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop that assigns b = a + [x] and declares c = d + [x]
   - Expected: n equals `0)  # oracle: only a self-referencing rebuild grows quadratically`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop that assigns b = a + [x] and declares c = d + [x]")
val n = count_of("COLL001", ["fn copy(a: [i64]):", "    var b = []", "    for x in a:", "        b = a + [x]", "        val c = a + [x]", "        val d = x + 1", "        val e = a.len()"])
expect(n).to_equal(0)  # oracle: only a self-referencing rebuild grows quadratically
```

</details>

#### Statements nested in a branch below the loop header

<details>
<summary>Advanced: reports a concat and a string append inside an if in the loop body</summary>

#### reports a concat and a string append inside an if in the loop body

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse the audit fixture: both appends sit one block below the loop
- Expect each append reported exactly once
   - Expected: count_code(warnings, "COLL001") equals `1)  # oracle: one array concat in the then-branch`
   - Expected: count_code(warnings, "COLL006") equals `1)  # oracle: one text append in the then-branch`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse the audit fixture: both appends sit one block below the loop")
val warnings = analyze(src(["fn build(items: [i64]) -> [i64]:", "    var out: [i64] = []", "    var s = \"\"", "    for x in items:", "        if x > 0:", "            out = out + [x]", "            s = s + \"a\"", "    out"]))
step("Expect each append reported exactly once")
expect(count_code(warnings, "COLL001")).to_equal(1)  # oracle: one array concat in the then-branch
expect(count_code(warnings, "COLL006")).to_equal(1)  # oracle: one text append in the then-branch
```

</details>


</details>

#### reports a concat that sits in the else branch

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop whose only concat is in the else branch
   - Expected: count_of("COLL001", ["fn split(items: [i64]) -> [i64]:", "    var out: [i64] = []", "    for x in items:", "        if x > 0:", "            pass", "        else:", "            out = out + [x]", "    out"]) equals `1)  # oracle: the else-branch concat runs per iteration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop whose only concat is in the else branch")
expect(count_of("COLL001", ["fn split(items: [i64]) -> [i64]:", "    var out: [i64] = []", "    for x in items:", "        if x > 0:", "            pass", "        else:", "            out = out + [x]", "    out"])).to_equal(1)  # oracle: the else-branch concat runs per iteration
```

</details>

#### reports a string append that sits in an elif branch

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop whose only text append is in the elif branch
   - Expected: count_of("COLL006", ["fn label(items: [i64]) -> text:", "    var s = \"\"", "    for x in items:", "        if x > 10:", "            pass", "        elif x > 0:", "            s = s + \"p\"", "    s"]) equals `1)  # oracle: the elif-branch append runs per iteration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop whose only text append is in the elif branch")
expect(count_of("COLL006", ["fn label(items: [i64]) -> text:", "    var s = \"\"", "    for x in items:", "        if x > 10:", "            pass", "        elif x > 0:", "            s = s + \"p\"", "    s"])).to_equal(1)  # oracle: the elif-branch append runs per iteration
```

</details>

#### reports a concat two branches deep exactly once

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop with an if nested inside an if
   - Expected: count_of("COLL001", ["fn deep(items: [i64]) -> [i64]:", "    var out: [i64] = []", "    for x in items:", "        if x > 0:", "            if x < 9:", "                out = out + [x]", "    out"]) equals `1)  # oracle: one statement, reported once`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop with an if nested inside an if")
expect(count_of("COLL001", ["fn deep(items: [i64]) -> [i64]:", "    var out: [i64] = []", "    for x in items:", "        if x > 0:", "            if x < 9:", "                out = out + [x]", "    out"])).to_equal(1)  # oracle: one statement, reported once
```

</details>

<details>
<summary>Advanced: reports a concat inside an inner loop once, not once per enclosing loop</summary>

#### reports a concat inside an inner loop once, not once per enclosing loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse an if that holds a nested loop with a concat
   - Expected: count_of("COLL001", ["fn grid(rows: [[i64]]) -> [i64]:", "    var out: [i64] = []", "    for row in rows:", "        if row.len() > 0:", "            for x in row:", "                out = out + [x]", "    out"]) equals `1)  # oracle: the inner loop owns the finding`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse an if that holds a nested loop with a concat")
expect(count_of("COLL001", ["fn grid(rows: [[i64]]) -> [i64]:", "    var out: [i64] = []", "    for row in rows:", "        if row.len() > 0:", "            for x in row:", "                out = out + [x]", "    out"])).to_equal(1)  # oracle: the inner loop owns the finding
```

</details>


</details>

<details>
<summary>Advanced: reports a concat in a loop nested in a while loop</summary>

#### reports a concat in a loop nested in a while loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a while loop that holds a for loop with a concat
   - Expected: count_of("COLL001", ["fn grid(rows: [[i64]]) -> [i64]:", "    var out: [i64] = []", "    var i = 0", "    while i < rows.len():", "        for x in rows[i]:", "            out = out + [x]", "        i = i + 1", "    out"]) equals `1)  # oracle: the for loop owns the finding`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a while loop that holds a for loop with a concat")
expect(count_of("COLL001", ["fn grid(rows: [[i64]]) -> [i64]:", "    var out: [i64] = []", "    var i = 0", "    while i < rows.len():", "        for x in rows[i]:", "            out = out + [x]", "        i = i + 1", "    out"])).to_equal(1)  # oracle: the for loop owns the finding
```

</details>


</details>

<details>
<summary>Advanced: reports a concat in a loop that is nested in a top-level if</summary>

#### reports a concat in a loop that is nested in a top-level if

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse an if at function level that holds the loop
   - Expected: count_of("COLL001", ["fn maybe(flag: bool, xs: [i64]) -> [i64]:", "    var out: [i64] = []", "    if flag:", "        for x in xs:", "            out = out + [x]", "    out"]) equals `1)  # oracle: the walker descends into function-level branches`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse an if at function level that holds the loop")
expect(count_of("COLL001", ["fn maybe(flag: bool, xs: [i64]) -> [i64]:", "    var out: [i64] = []", "    if flag:", "        for x in xs:", "            out = out + [x]", "    out"])).to_equal(1)  # oracle: the walker descends into function-level branches
```

</details>


</details>

<details>
<summary>Advanced: stays silent on a branch concat when no loop encloses the if</summary>

#### stays silent on a branch concat when no loop encloses the if

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse an if with a concat and no loop
   - Expected: count_of("COLL001", ["fn maybe(flag: bool) -> [i64]:", "    var out: [i64] = []", "    if flag:", "        out = out + [1]", "    out"]) equals `0)  # oracle: one conditional concat is not O(n^2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse an if with a concat and no loop")
expect(count_of("COLL001", ["fn maybe(flag: bool) -> [i64]:", "    var out: [i64] = []", "    if flag:", "        out = out + [1]", "    out"])).to_equal(0)  # oracle: one conditional concat is not O(n^2)
```

</details>


</details>

#### COLL002 array membership test in a loop

<details>
<summary>Advanced: reports .contains() as a statement inside a while loop</summary>

#### reports .contains() as a statement inside a while loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a while loop that probes an array each step
   - Expected: count_of("COLL002", ["fn search(data: [i64]):", "    var i = 0", "    while i < 100:", "        data.contains(i)", "        i = i + 1"]) equals `1)  # oracle: one probe per iteration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a while loop that probes an array each step")
expect(count_of("COLL002", ["fn search(data: [i64]):", "    var i = 0", "    while i < 100:", "        data.contains(i)", "        i = i + 1"])).to_equal(1)  # oracle: one probe per iteration
```

</details>


</details>

<details>
<summary>Advanced: reports .contains() used as an if condition in a loop</summary>

#### reports .contains() used as an if condition in a loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop that branches on a membership test
   - Expected: count_of("COLL002", ["fn dedup(xs: [i64], seen: [i64]):", "    for x in xs:", "        if seen.contains(x):", "            pass"]) equals `1)  # oracle: the condition runs per iteration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop that branches on a membership test")
expect(count_of("COLL002", ["fn dedup(xs: [i64], seen: [i64]):", "    for x in xs:", "        if seen.contains(x):", "            pass"])).to_equal(1)  # oracle: the condition runs per iteration
```

</details>


</details>

<details>
<summary>Advanced: stays silent on .contains() outside any loop</summary>

#### stays silent on .contains() outside any loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a single membership test
   - Expected: count_of("COLL002", ["fn check(data: [i64]):", "    data.contains(5)"]) equals `0)  # oracle: a single probe is O(n) once`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a single membership test")
expect(count_of("COLL002", ["fn check(data: [i64]):", "    data.contains(5)"])).to_equal(0)  # oracle: a single probe is O(n) once
```

</details>


</details>

#### COLL003 queue drain with remove(0)

<details>
<summary>Advanced: reports .remove(0) inside a while loop</summary>

#### reports .remove(0) inside a while loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a drain loop that shifts the array every step
   - Expected: count_of("COLL003", ["fn drain(queue: [i64]):", "    while queue.len() > 0:", "        queue.remove(0)"]) equals `1)  # oracle: one front removal per iteration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a drain loop that shifts the array every step")
expect(count_of("COLL003", ["fn drain(queue: [i64]):", "    while queue.len() > 0:", "        queue.remove(0)"])).to_equal(1)  # oracle: one front removal per iteration
```

</details>


</details>

#### stays silent on other remove calls

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse removals by a non-zero literal, by a variable, and with two arguments
   - Expected: n equals `0)  # oracle: only a single literal index 0 is the drain shape`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse removals by a non-zero literal, by a variable, and with two arguments")
val n = count_of("COLL003", ["fn drain(queue: [i64], i: i64):", "    while queue.len() > 0:", "        queue.remove(1)", "        queue.remove(i)", "        queue.remove(0, 1)", "        queue.pop()"])
expect(n).to_equal(0)  # oracle: only a single literal index 0 is the drain shape
```

</details>

#### COLL004 loop-invariant accessor

<details>
<summary>Advanced: reports external len, is_empty, first and last statements in a for loop</summary>

#### reports external len, is_empty, first and last statements in a for loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop that re-reads four accessors of another array
   - Expected: n equals `4)  # oracle: each accessor has a receiver that does not change per iteration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop that re-reads four accessors of another array")
val n = count_of("COLL004", ["fn process(data: [i64]):", "    for x in 0..100:", "        data.len()", "        data.is_empty()", "        data.first()", "        data.last()"])
expect(n).to_equal(4)  # oracle: each accessor has a receiver that does not change per iteration
```

</details>


</details>

<details>
<summary>Advanced: stays silent on the loop variable, a non-accessor, a field receiver and a while loop</summary>

#### stays silent on the loop variable, a non-accessor, a field receiver and a while loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse the look-alike accessor shapes
   - Expected: n equals `0)  # oracle: a while loop has no loop variable to compare against`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse the look-alike accessor shapes")
val n = count_of("COLL004", ["fn process(items: [[i64]], data: [i64]):", "    for item in items:", "        item.len()", "        data.push(1)", "        self.data.len()", "    while true:", "        data.len()"])
expect(n).to_equal(0)  # oracle: a while loop has no loop variable to compare against
```

</details>


</details>

#### COLL005 chained filters

#### reports .filter().filter() as a declaration and as a statement

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse two filter chains, one bound and one discarded
   - Expected: n equals `2)  # oracle: two passes where one suffices, twice`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse two filter chains, one bound and one discarded")
val n = count_of("COLL005", ["fn process(data: [i64]):", "    val result = data.filter(\\x: x > 0).filter(\\x: x < 100)", "    data.filter(\\x: x > 0).filter(\\x: x < 9)"])
expect(n).to_equal(2)  # oracle: two passes where one suffices, twice
```

</details>

<details>
<summary>Advanced: reports chained filters inside a loop, an if and a block</summary>

#### reports chained filters inside a loop, an if and a block

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse chains nested below for, while and if statements
   - Expected: n equals `3)  # oracle: COLL005 is reported wherever the chain sits`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse chains nested below for, while and if statements")
val n = count_of("COLL005", ["fn process(data: [i64], flag: bool):", "    for x in data:", "        val a = data.filter(\\y: y > x).filter(\\y: y < 9)", "    while flag:", "        val b = data.filter(\\y: y > 0).filter(\\y: y < 9)", "    if flag:", "        val c = data.filter(\\y: y > 0).filter(\\y: y < 9)"])
expect(n).to_equal(3)  # oracle: COLL005 is reported wherever the chain sits
```

</details>


</details>

#### stays silent on a single filter and on map then filter

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse one filter and a map followed by a filter
   - Expected: n equals `0)  # oracle: only filter-on-filter is the merge candidate`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse one filter and a map followed by a filter")
val n = count_of("COLL005", ["fn process(data: [i64]):", "    val result = data.filter(\\x: x > 0)", "    val other = data.map(\\x: x + 1).filter(\\x: x > 0)", "    data.len()"])
expect(n).to_equal(0)  # oracle: only filter-on-filter is the merge candidate
```

</details>

#### COLL006 text append in a loop

#### reports append, prepend and compound forms on a text target

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop over a text parameter with three append shapes
   - Expected: n equals `3)  # oracle: each shape copies the whole accumulated text`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop over a text parameter with three append shapes")
val n = count_of("COLL006", ["fn render(s: text, xs: [i64]) -> text:", "    var out: text = \"\"", "    for x in xs:", "        out = out + s", "        out = s + out", "        out += s", "    out"])
expect(n).to_equal(3)  # oracle: each shape copies the whole accumulated text
```

</details>

#### uses a text-valued right-hand side as evidence for an unannotated target

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse appends whose only text evidence is the appended value
   - Expected: n equals `3)  # oracle: a text-valued operand proves the target is text`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse appends whose only text evidence is the appended value")
val n = count_of("COLL006", ["fn render(xs: [i64]):", "    for x in xs:", "        acc = acc + x.to_text()", "        acc2 = \"{{x}}\" + acc2", "        acc3 += \"x\""])
expect(n).to_equal(3)  # oracle: a text-valued operand proves the target is text
```

</details>

#### uses assignment and initializer text evidence collected anywhere in the function

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a body where the text evidence sits in nested statements
   - Expected: n equals `2)  # oracle: both targets have text evidence from an assignment`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a body where the text evidence sits in nested statements")
val n = count_of("COLL006", ["fn render(xs: [i64], flag: bool):", "    if flag:", "        label = \"a\"", "    for x in xs:", "        val name = x.to_text()", "        label = label + name", "        while flag:", "            other = \"b\"", "    for y in xs:", "        other = other + other"])
expect(n).to_equal(2)  # oracle: both targets have text evidence from an assignment
```

</details>

#### stays silent on numeric accumulation and on builder appends

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse integer accumulators and builder-typed targets
   - Expected: n equals `0)  # oracle: no target has text evidence, or it is provably not text`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse integer accumulators and builder-typed targets")
val n = count_of("COLL006", ["fn sum(xs: [i64]) -> i64:", "    var total = 0", "    var n: i64 = 0", "    var sb = StringBuilder.new()", "    var buf = text_buffer()", "    for x in xs:", "        total = total + x", "        n += 1", "        sb = sb + \"a\"", "        buf += \"b\"", "        self.s += \"c\"", "        s = s + [x]", "        t += [x]", "    total"])
expect(n).to_equal(0)  # oracle: no target has text evidence, or it is provably not text
```

</details>

#### stays silent when neither operand is the target

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse text assignments that do not reuse the target
   - Expected: n equals `0)  # oracle: a fresh value is not an accumulating copy`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse text assignments that do not reuse the target")
val n = count_of("COLL006", ["fn render(a: text, b: text, xs: [i64]):", "    for x in xs:", "        a = b + \"x\"", "        a = b * 2"])
expect(n).to_equal(0)  # oracle: a fresh value is not an accumulating copy
```

</details>

#### raises COLL006 to ERROR under robust and stricter safety profiles

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Map each safety profile name to the reported severity
   - Expected: coll006_severity_for_profile("robust") equals `"ERROR")  # oracle: owner decision 2026-11-07`
   - Expected: coll006_severity_for_profile("critical") equals `"ERROR")  # oracle: critical is stricter than robust`
   - Expected: coll006_severity_for_profile("verified") equals `"ERROR")  # oracle: verified is the strictest profile`
   - Expected: coll006_severity_for_profile("") equals `"WARN")  # oracle: no profile keeps the default`
- Read the profile from SIMPLE_SAFETY_PROFILE when a finding is built
   - Expected: warnings.len() equals `1)  # oracle: one append in the fixture`
   - Expected: warnings[0].severity equals `"ERROR")  # oracle: the environment profile reaches the finding`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Map each safety profile name to the reported severity")
expect(coll006_severity_for_profile("robust")).to_equal("ERROR")  # oracle: owner decision 2026-11-07
expect(coll006_severity_for_profile("critical")).to_equal("ERROR")  # oracle: critical is stricter than robust
expect(coll006_severity_for_profile("verified")).to_equal("ERROR")  # oracle: verified is the strictest profile
expect(coll006_severity_for_profile("")).to_equal("WARN")  # oracle: no profile keeps the default
step("Read the profile from SIMPLE_SAFETY_PROFILE when a finding is built")
val saved = env_get("SIMPLE_SAFETY_PROFILE")
env_set("SIMPLE_SAFETY_PROFILE", "robust")
val warnings = analyze(src(["fn f(s: text, xs: [i64]):", "    for x in xs:", "        s = s + \"a\""]))
env_set("SIMPLE_SAFETY_PROFILE", saved)
expect(warnings.len()).to_equal(1)  # oracle: one append in the fixture
expect(warnings[0].severity).to_equal("ERROR")  # oracle: the environment profile reaches the finding
```

</details>

#### COLL007 array rebuilt to drop its last element

#### reports arr = arr[0:n] as a statement and as an expression

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop that rebuilds the array with a slice of itself
   - Expected: count_of("COLL007", ["fn trim(arr: [i64]):", "    while arr.len() > 1:", "        arr = arr[0:arr.len() - 1]"]) equals `1)  # oracle: the statement form copies the array`
- Build the expression form `arr = arr[0:1]` directly
   - Expected: is_array_rebuild_pop(rebuild) is true
   - Expected: is_array_rebuild_pop(target) is false
   - Expected: is_array_rebuild_target_value(target, -1) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop that rebuilds the array with a slice of itself")
expect(count_of("COLL007", ["fn trim(arr: [i64]):", "    while arr.len() > 1:", "        arr = arr[0:arr.len() - 1]"])).to_equal(1)  # oracle: the statement form copies the array
step("Build the expression form `arr = arr[0:1]` directly")
ast_reset()
val target = expr_ident("arr", 0)
val rebuild = expr_assign(target, expr_slice(expr_ident("arr", 0), expr_int_lit(0, 0), expr_int_lit(1, 0), 0), 0)
expect(is_array_rebuild_pop(rebuild)).to_equal(true)  # oracle: the expression form is the same rebuild
expect(is_array_rebuild_pop(target)).to_equal(false)  # oracle: a bare name is not an assignment
expect(is_array_rebuild_target_value(target, -1)).to_equal(false)  # oracle: a missing value is not a rebuild
```

</details>

#### stays silent on a slice of another array and on a non-slice value

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse assignments that slice a different array or assign a literal
   - Expected: n equals `0)  # oracle: only a self-slice is the pop shape`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse assignments that slice a different array or assign a literal")
val n = count_of("COLL007", ["fn trim(a: [i64], b: [i64]):", "    for x in a:", "        a = b[0:2]", "        a = [1]", "        a = f()[0:1]"])
expect(n).to_equal(0)  # oracle: only a self-slice is the pop shape
```

</details>

#### COLL008 unbounded module-level array growth

#### reports a push to a module var that the function never resets

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a module var and a function that only pushes to it
   - Expected: n equals `1)  # oracle: one global, reported once however many pushes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a module var and a function that only pushes to it")
val n = count_of("COLL008", ["struct Point:", "    x: i64", "var log_lines = []", "fn record(x: text):", "    log_lines.push(x)", "    other.push(x)", "    log_lines.push(x)"])
expect(n).to_equal(1)  # oracle: one global, reported once however many pushes
```

</details>

<details>
<summary>Advanced: reports pushes nested in loops and branches</summary>

#### reports pushes nested in loops and branches

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse pushes below for, while and if statements
   - Expected: n equals `2)  # oracle: two distinct globals grow`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse pushes below for, while and if statements")
val n = count_of("COLL008", ["var events = []", "var spans = []", "fn record(xs: [i64], flag: bool):", "    for x in xs:", "        events.push(x)", "    while flag:", "        spans.push(1)", "    if flag:", "        events.push(2)"])
expect(n).to_equal(2)  # oracle: two distinct globals grow
```

</details>


</details>

#### stays silent when the function resets the global

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse functions that reassign, clear, reset or trim the global
   - Expected: n equals `0)  # oracle: a reset bounds the growth`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse functions that reassign, clear, reset or trim the global")
val n = count_of("COLL008", ["var a = []", "var b = []", "var c = []", "var d = []", "fn f(x: i64, flag: bool):", "    a.push(x)", "    a = []", "    b.push(x)", "    b.clear()", "    c.push(x)", "    if flag:", "        c.reset()", "    d.push(x)", "    for y in [1]:", "        d.trim()", "    d.len()"])
expect(n).to_equal(0)  # oracle: a reset bounds the growth
```

</details>

#### stays silent when a capacity guard returns before the push

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a len >= capacity guard whose branch returns, then the push
   - Expected: n equals `0)  # oracle: the dominating guard bounds the array`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a len >= capacity guard whose branch returns, then the push")
val n = count_of("COLL008", ["var ring = []", "fn add(x: i64):", "    if ring.len() >= 64:", "        if true:", "            return", "    ring.push(x)"])
expect(n).to_equal(0)  # oracle: the dominating guard bounds the array
```

</details>

#### still reports when the guard does not bound this push

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse guards with the wrong operator, a non-returning body, another array, and a push before the guard
   - Expected: n equals `4)  # oracle: none of the four guards bounds its push`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse guards with the wrong operator, a non-returning body, another array, and a push before the guard")
val n = count_of("COLL008", ["var a = []", "var b = []", "var c = []", "var d = []", "fn f(x: i64, other: [i64]):", "    if a.len() > 64:", "        return", "    a.push(x)", "    if b.len() >= 64:", "        x = 1", "    b.push(x)", "    if other.len() >= 64:", "        return", "    c.push(x)", "    if d.len():", "        return", "    d.push(x)", "    if x >= 1:", "        return"])
expect(n).to_equal(4)  # oracle: none of the four guards bounds its push
```

</details>

#### reports nothing when the module has no module-level vars

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a function that pushes to a local
   - Expected: count_of("COLL008", ["fn f(x: i64):", "    var local = []", "    local.push(x)"]) equals `0)  # oracle: only module-level storage outlives the call`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a function that pushes to a local")
expect(count_of("COLL008", ["fn f(x: i64):", "    var local = []", "    local.push(x)"])).to_equal(0)  # oracle: only module-level storage outlives the call
```

</details>

#### COLL019 mutation through indexed access

#### reports a mutating call on a dict index and on a field of an indexed element

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse dict-typed parameters and locals, and a field through an index
   - Expected: n equals `7)  # oracle: seven mutations, each updates a discarded copy`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse dict-typed parameters and locals, and a field through an index")
val n = count_of("COLL019", ["fn f(d: {{text: [i64]}}, a: [Pair], k: text):", "    var m = {{}}", "    var typed: {{text: [i64]}} = {{}}", "    d[k].push(1)", "    m[k].insert(0, 1)", "    typed[k].clear()", "    a[0].items.push(2)", "    for x in [1]:", "        m[k].sort()", "    while false:", "        m[k].pop()", "    if true:", "        d[k].remove(0)"])
expect(n).to_equal(7)  # oracle: seven mutations, each updates a discarded copy
```

</details>

#### stays silent on reads, on arrays of arrays and on plain receivers

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse read-only calls and in-place mutations
   - Expected: n equals `0)  # oracle: only a copy-producing receiver loses the write`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse read-only calls and in-place mutations")
val n = count_of("COLL019", ["fn f(d: {{text: [i64]}}, b: [[i64]], k: text):", "    d[k].len()", "    b[0].push(1)", "    d.push(1)", "    self.rows[0].push(1)", "    a.b.push(1)", "    d[k] = [1]"])
expect(n).to_equal(0)  # oracle: only a copy-producing receiver loses the write
```

</details>

#### classifies the mutating method names and the dict type tags

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Check each method name the rule treats as mutating
   - Expected: is_mutating_collection_method(name) is true
   - Expected: is_mutating_collection_method("len") is false
- Check the dict type tag range
   - Expected: is_dict_type_tag(TYPE_DICT) is true
   - Expected: is_dict_type_tag(TYPE_DICT_BASE + 3) is true
   - Expected: is_dict_type_tag(TYPE_TUPLE_BASE) is false
   - Expected: is_dict_type_tag(TYPE_TEXT) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Check each method name the rule treats as mutating")
for name in ["push", "pop", "insert", "remove", "clear", "sort", "append", "extend", "push_front", "push_back", "enqueue", "dequeue"]:
    expect(is_mutating_collection_method(name)).to_equal(true)  # oracle: listed in the rule's mutating set
expect(is_mutating_collection_method("len")).to_equal(false)  # oracle: a read-only method is fine on a copy
step("Check the dict type tag range")
expect(is_dict_type_tag(TYPE_DICT)).to_equal(true)  # oracle: the bare dict tag
expect(is_dict_type_tag(TYPE_DICT_BASE + 3)).to_equal(true)  # oracle: a dict specialization
expect(is_dict_type_tag(TYPE_TUPLE_BASE)).to_equal(false)  # oracle: the range ends at the tuple base
expect(is_dict_type_tag(TYPE_TEXT)).to_equal(false)  # oracle: text is not a dict
```

</details>

#### Detector contracts on hand-built nodes

#### rejects a missing node in every shape matcher

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Pass index -1 to each matcher
   - Expected: is_concat_assign_expr(-1) is false
   - Expected: is_contains_call(-1) is false
   - Expected: is_remove_zero_call(-1) is false
   - Expected: is_loop_invariant_call(-1, "x") is false
   - Expected: is_text_valued_expr(-1) is false
   - Expected: is_string_concat_target_value(-1, -1, [], []) is false
   - Expected: is_string_concat_assign_expr(-1, [], []) is false
   - Expected: is_array_rebuild_pop(-1) is false
   - Expected: is_self_concat_init("x", -1) is false
   - Expected: is_chained_filter(-1) is false
   - Expected: index_mutation_kind(-1, []) equals `0)  # oracle: no node, no mutation`
   - Expected: expr_names_builder(-1) is false
   - Expected: is_len_call_for(-1, "g") is false
   - Expected: is_capacity_return_guard(-1, "g") is false
   - Expected: is_push_of_global(-1, "g") is false
- Pass a list holding -1 to each statement walker
   - Expected: check_fn_body([-1], "f", [], []).len() equals `0)  # oracle: a missing statement is skipped`
   - Expected: check_loop_body([-1], "f", "x", [], []).len() equals `0)  # oracle: a missing statement is skipped`
   - Expected: check_expr_for_loops(-1, "f", [], []).len() equals `0)  # oracle: no expression, no loop`
   - Expected: collect_text_var_names([-1], []).len() equals `0)  # oracle: nothing to collect`
   - Expected: collect_nontext_var_names([-1]).len() equals `0)  # oracle: nothing to collect`
   - Expected: collect_dict_var_names([-1], []).len() equals `0)  # oracle: nothing to collect`
   - Expected: find_pushed_globals([-1], ["g"]).len() equals `0)  # oracle: nothing pushed`
   - Expected: find_reset_globals([-1], ["g"]).len() equals `0)  # oracle: nothing reset`
   - Expected: has_bounded_push([-1], "g") is false
   - Expected: body_returns([-1]) is false
   - Expected: check_stmts_for_chained_filter([-1], "f").len() equals `0)  # oracle: nothing chained`
   - Expected: check_stmts_for_index_mutation([-1], "f", []).len() equals `0)  # oracle: nothing mutated`
   - Expected: name_in_list(["a"], "") is false
   - Expected: assign_stmt_value(stmt_block_stmt([], 0)) equals `-1)  # oracle: a statement without a value`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Pass index -1 to each matcher")
ast_reset()
expect(is_concat_assign_expr(-1)).to_equal(false)  # oracle: no node, no shape
expect(is_contains_call(-1)).to_equal(false)  # oracle: no node, no shape
expect(is_remove_zero_call(-1)).to_equal(false)  # oracle: no node, no shape
expect(is_loop_invariant_call(-1, "x")).to_equal(false)  # oracle: no node, no shape
expect(is_text_valued_expr(-1)).to_equal(false)  # oracle: no node, no text
expect(is_string_concat_target_value(-1, -1, [], [])).to_equal(false)  # oracle: no node, no shape
expect(is_string_concat_assign_expr(-1, [], [])).to_equal(false)  # oracle: no node, no shape
expect(is_array_rebuild_pop(-1)).to_equal(false)  # oracle: no node, no shape
expect(is_self_concat_init("x", -1)).to_equal(false)  # oracle: a declaration without initializer
expect(is_chained_filter(-1)).to_equal(false)  # oracle: no node, no shape
expect(index_mutation_kind(-1, [])).to_equal(0)  # oracle: no node, no mutation
expect(expr_names_builder(-1)).to_equal(false)  # oracle: no node, no builder
expect(is_len_call_for(-1, "g")).to_equal(false)  # oracle: no node, no len call
expect(is_capacity_return_guard(-1, "g")).to_equal(false)  # oracle: no statement, no guard
expect(is_push_of_global(-1, "g")).to_equal(false)  # oracle: no statement, no push
step("Pass a list holding -1 to each statement walker")
expect(check_fn_body([-1], "f", [], []).len()).to_equal(0)  # oracle: a missing statement is skipped
expect(check_loop_body([-1], "f", "x", [], []).len()).to_equal(0)  # oracle: a missing statement is skipped
expect(check_expr_for_loops(-1, "f", [], []).len()).to_equal(0)  # oracle: no expression, no loop
expect(collect_text_var_names([-1], []).len()).to_equal(0)  # oracle: nothing to collect
expect(collect_nontext_var_names([-1]).len()).to_equal(0)  # oracle: nothing to collect
expect(collect_dict_var_names([-1], []).len()).to_equal(0)  # oracle: nothing to collect
expect(find_pushed_globals([-1], ["g"]).len()).to_equal(0)  # oracle: nothing pushed
expect(find_reset_globals([-1], ["g"]).len()).to_equal(0)  # oracle: nothing reset
expect(has_bounded_push([-1], "g")).to_equal(false)  # oracle: nothing bounded
expect(body_returns([-1])).to_equal(false)  # oracle: nothing returns
expect(check_stmts_for_chained_filter([-1], "f").len()).to_equal(0)  # oracle: nothing chained
expect(check_stmts_for_index_mutation([-1], "f", []).len()).to_equal(0)  # oracle: nothing mutated
expect(name_in_list(["a"], "")).to_equal(false)  # oracle: the empty name is never a member
expect(assign_stmt_value(stmt_block_stmt([], 0))).to_equal(-1)  # oracle: a statement without a value
```

</details>

<details>
<summary>Advanced: walks an expression-level for and while loop</summary>

#### walks an expression-level for and while loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Build `for x in xs: out = out + [x]` as an expression statement
   - Expected: count_code(fw, "COLL001") equals `1)  # oracle: the expression loop body is loop work`
- Build the same body under an expression-level while loop
   - Expected: count_code(ww, "COLL001") equals `1)  # oracle: the while body is loop work too`
- Walk an expression statement that is not a loop
   - Expected: check_expr_for_loops(expr_ident("y", 0), "f", [], []).len() equals `0)  # oracle: no loop, no finding`
- Walk dict mutations under both expression-level loops
   - Expected: check_stmts_for_index_mutation(loops, "f", []).len() equals `0)  # oracle: a call receiver is not an index`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Build `for x in xs: out = out + [x]` as an expression statement")
ast_reset()
val concat = expr_assign(expr_ident("out", 0), expr_binary(TOK_PLUS, expr_ident("out", 0), expr_array_lit([expr_ident("x", 0)], 0), 0), 0)
val for_loop = expr_for_expr("x", expr_ident("xs", 0), [stmt_expr_stmt(concat, 0)], 0)
val fw = check_fn_body([stmt_expr_stmt(for_loop, 0)], "f", [], [])
expect(count_code(fw, "COLL001")).to_equal(1)  # oracle: the expression loop body is loop work
step("Build the same body under an expression-level while loop")
val while_loop = expr_while_expr(expr_ident("go", 0), [stmt_expr_stmt(concat, 0)], 0)
val ww = check_fn_body([stmt_expr_stmt(while_loop, 0)], "f", [], [])
expect(count_code(ww, "COLL001")).to_equal(1)  # oracle: the while body is loop work too
step("Walk an expression statement that is not a loop")
expect(check_expr_for_loops(expr_ident("y", 0), "f", [], []).len()).to_equal(0)  # oracle: no loop, no finding
step("Walk dict mutations under both expression-level loops")
val mutation = expr_method_call(expr_call(expr_ident("f", 0), [], 0), "push", [expr_int_lit(1, 0)], 0)
val loops = [stmt_expr_stmt(expr_for_expr("x", expr_ident("xs", 0), [stmt_expr_stmt(mutation, 0)], 0), 0), stmt_expr_stmt(expr_while_expr(expr_ident("go", 0), [], 0), 0)]
expect(check_stmts_for_index_mutation(loops, "f", []).len()).to_equal(0)  # oracle: a call receiver is not an index
```

</details>


</details>

#### accepts only text evidence it can see in the syntax

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Classify the text-returning method names
   - Expected: is_text_returning_method(name) is true
   - Expected: is_text_returning_method("split") is false
- Classify expression shapes
   - Expected: is_text_valued_expr(expr_string_lit("a", 0)) is true
   - Expected: is_text_valued_expr(expr_binary(TOK_PLUS, expr_ident("a", 0), expr_string_lit("b", 0), 0)) is true
   - Expected: is_text_valued_expr(expr_binary(TOK_PLUS, expr_ident("a", 0), expr_ident("b", 0), 0)) is false
   - Expected: is_text_valued_expr(expr_binary(TOK_PLUS + 1, expr_string_lit("a", 0), expr_ident("b", 0), 0)) is false
   - Expected: is_text_valued_expr(expr_int_lit(1, 0)) is false
- Classify builder-shaped initializers
   - Expected: expr_names_builder(expr_call(expr_ident("make_buffer", 0), [], 0)) is true
   - Expected: expr_names_builder(expr_int_lit(1, 0)) is false
   - Expected: expr_names_builder(expr_call(expr_ident("make", 0), [], 0)) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Classify the text-returning method names")
for name in ["to_text", "to_string", "to_str", "fmt", "format", "join", "trim", "trim_start", "trim_end", "to_upper", "to_lower", "to_uppercase", "to_lowercase", "substring", "substr", "replace", "pad_left", "pad_right"]:
    expect(is_text_returning_method(name)).to_equal(true)  # oracle: the name cannot return a collection
expect(is_text_returning_method("split")).to_equal(false)  # oracle: split returns an array
step("Classify expression shapes")
ast_reset()
expect(is_text_valued_expr(expr_string_lit("a", 0))).to_equal(true)  # oracle: a string literal is text
expect(is_text_valued_expr(expr_binary(TOK_PLUS, expr_ident("a", 0), expr_string_lit("b", 0), 0))).to_equal(true)  # oracle: a text operand makes the sum text
expect(is_text_valued_expr(expr_binary(TOK_PLUS, expr_ident("a", 0), expr_ident("b", 0), 0))).to_equal(false)  # oracle: two names prove nothing
expect(is_text_valued_expr(expr_binary(TOK_PLUS + 1, expr_string_lit("a", 0), expr_ident("b", 0), 0))).to_equal(false)  # oracle: only + concatenates
expect(is_text_valued_expr(expr_int_lit(1, 0))).to_equal(false)  # oracle: an integer is not text
step("Classify builder-shaped initializers")
expect(expr_names_builder(expr_call(expr_ident("make_buffer", 0), [], 0))).to_equal(true)  # oracle: a callee named buffer
expect(expr_names_builder(expr_int_lit(1, 0))).to_equal(false)  # oracle: a literal names nothing
expect(expr_names_builder(expr_call(expr_ident("make", 0), [], 0))).to_equal(false)  # oracle: an unrelated callee
```

</details>

#### rejects a node whose children are missing or of the wrong kind

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- COLL001 matchers: a missing target, value or operand, a non-name target
   - Expected: is_concat_assign_target_value(-1, arr) is false
   - Expected: is_concat_assign_target_value(x, -1) is false
   - Expected: is_concat_assign_target_value(x, expr_binary(TOK_PLUS, x, -1, 0)) is false
   - Expected: is_concat_assign_target_value(x, expr_binary(TOK_PLUS, -1, arr, 0)) is false
   - Expected: is_concat_assign_target_value(call, expr_binary(TOK_PLUS, x, arr, 0)) is false
   - Expected: is_concat_assign_expr(expr_assign(x, expr_int_lit(1, 0), 0)) is false
   - Expected: is_concat_assign_expr(expr_compound_assign(TOK_PLUS, x, -1, 0)) is false
   - Expected: is_self_concat_init("x", expr_binary(TOK_PLUS + 1, x, arr, 0)) is false
   - Expected: is_self_concat_init("x", expr_binary(TOK_PLUS, call, arr, 0)) is false
   - Expected: is_self_concat_init("x", expr_int_lit(1, 0)) is false
- COLL002-COLL004 matchers: a missing argument or receiver
   - Expected: is_remove_zero_call(expr_method_call(x, "remove", [-1], 0)) is false
   - Expected: is_loop_invariant_call(expr_method_call(-1, "len", [], 0), "y") is false
   - Expected: is_chained_filter(expr_method_call(-1, "filter", [], 0)) is false
- COLL006 matchers: missing pieces, non-name targets, array operands, non-plus compounds
   - Expected: is_text_valued_expr(expr_binary(TOK_PLUS, expr_string_lit("a", 0), x, 0)) is true
   - Expected: is_string_concat_target_value(-1, x, [], []) is false
   - Expected: is_string_concat_target_value(s, -1, [], []) is false
   - Expected: is_string_concat_target_value(call, expr_binary(TOK_PLUS, call, x, 0), [], []) is false
   - Expected: is_string_concat_target_value(s, expr_binary(TOK_PLUS, -1, s, 0), ["s"], []) is false
   - Expected: is_string_concat_target_value(s, expr_binary(TOK_PLUS, s, arr, 0), ["s"], []) is false
   - Expected: is_string_concat_target_value(s, expr_binary(TOK_PLUS, arr, s, 0), ["s"], []) is false
   - Expected: is_string_concat_assign_expr(expr_compound_assign(TOK_PLUS, s, -1, 0), ["s"], []) is false
   - Expected: is_string_concat_assign_expr(expr_compound_assign(TOK_PLUS, -1, expr_string_lit("a", 0), 0), [], []) is false
   - Expected: is_string_concat_assign_expr(expr_compound_assign(TOK_PLUS + 1, s, x, 0), ["s"], []) is false
- COLL007 matcher: a missing or foreign slice receiver
   - Expected: is_array_rebuild_target_value(-1, x) is false
   - Expected: is_array_rebuild_target_value(call, expr_slice(x, -1, -1, 0)) is false
   - Expected: is_array_rebuild_target_value(x, expr_slice(-1, -1, -1, 0)) is false
   - Expected: is_array_rebuild_target_value(x, expr_slice(call, -1, -1, 0)) is false
- Statement-assignment readers: a missing or non-name target
   - Expected: assign_stmt_target_name(stmt_assign_stmt(-1, x, 0)) equals `"")  # oracle: no target`
   - Expected: assign_stmt_target_name(stmt_assign_stmt(call, x, 0)) equals `"")  # oracle: a call target has no name`


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
ast_reset()
val x = expr_ident("x", 0)
val arr = expr_array_lit([x], 0)
val call = expr_call(expr_ident("f", 0), [], 0)
step("COLL001 matchers: a missing target, value or operand, a non-name target")
expect(is_concat_assign_target_value(-1, arr)).to_equal(false)  # oracle: no target
expect(is_concat_assign_target_value(x, -1)).to_equal(false)  # oracle: no value
expect(is_concat_assign_target_value(x, expr_binary(TOK_PLUS, x, -1, 0))).to_equal(false)  # oracle: no right operand
expect(is_concat_assign_target_value(x, expr_binary(TOK_PLUS, -1, arr, 0))).to_equal(false)  # oracle: no left operand
expect(is_concat_assign_target_value(call, expr_binary(TOK_PLUS, x, arr, 0))).to_equal(false)  # oracle: a call is not a rebuilt name
expect(is_concat_assign_expr(expr_assign(x, expr_int_lit(1, 0), 0))).to_equal(false)  # oracle: a plain store
expect(is_concat_assign_expr(expr_compound_assign(TOK_PLUS, x, -1, 0))).to_equal(false)  # oracle: += without a value
expect(is_self_concat_init("x", expr_binary(TOK_PLUS + 1, x, arr, 0))).to_equal(false)  # oracle: only + concatenates
expect(is_self_concat_init("x", expr_binary(TOK_PLUS, call, arr, 0))).to_equal(false)  # oracle: the left operand is not the name
expect(is_self_concat_init("x", expr_int_lit(1, 0))).to_equal(false)  # oracle: not a binary expression
step("COLL002-COLL004 matchers: a missing argument or receiver")
expect(is_remove_zero_call(expr_method_call(x, "remove", [-1], 0))).to_equal(false)  # oracle: no argument node
expect(is_loop_invariant_call(expr_method_call(-1, "len", [], 0), "y")).to_equal(false)  # oracle: no receiver node
expect(is_chained_filter(expr_method_call(-1, "filter", [], 0))).to_equal(false)  # oracle: no receiver node
step("COLL006 matchers: missing pieces, non-name targets, array operands, non-plus compounds")
val s = expr_ident("s", 0)
expect(is_text_valued_expr(expr_binary(TOK_PLUS, expr_string_lit("a", 0), x, 0))).to_equal(true)  # oracle: a text left operand makes the sum text
expect(is_string_concat_target_value(-1, x, [], [])).to_equal(false)  # oracle: no target
expect(is_string_concat_target_value(s, -1, [], [])).to_equal(false)  # oracle: no value
expect(is_string_concat_target_value(call, expr_binary(TOK_PLUS, call, x, 0), [], [])).to_equal(false)  # oracle: a call target
expect(is_string_concat_target_value(s, expr_binary(TOK_PLUS, -1, s, 0), ["s"], [])).to_equal(false)  # oracle: no left operand
expect(is_string_concat_target_value(s, expr_binary(TOK_PLUS, s, arr, 0), ["s"], [])).to_equal(false)  # oracle: an array operand is COLL001
expect(is_string_concat_target_value(s, expr_binary(TOK_PLUS, arr, s, 0), ["s"], [])).to_equal(false)  # oracle: an array operand is COLL001
expect(is_string_concat_assign_expr(expr_compound_assign(TOK_PLUS, s, -1, 0), ["s"], [])).to_equal(false)  # oracle: += without a value
expect(is_string_concat_assign_expr(expr_compound_assign(TOK_PLUS, -1, expr_string_lit("a", 0), 0), [], [])).to_equal(false)  # oracle: += without a target
expect(is_string_concat_assign_expr(expr_compound_assign(TOK_PLUS + 1, s, x, 0), ["s"], [])).to_equal(false)  # oracle: -= does not concatenate
step("COLL007 matcher: a missing or foreign slice receiver")
expect(is_array_rebuild_target_value(-1, x)).to_equal(false)  # oracle: no target
expect(is_array_rebuild_target_value(call, expr_slice(x, -1, -1, 0))).to_equal(false)  # oracle: a call target
expect(is_array_rebuild_target_value(x, expr_slice(-1, -1, -1, 0))).to_equal(false)  # oracle: no slice receiver
expect(is_array_rebuild_target_value(x, expr_slice(call, -1, -1, 0))).to_equal(false)  # oracle: a call receiver
step("Statement-assignment readers: a missing or non-name target")
expect(assign_stmt_target_name(stmt_assign_stmt(-1, x, 0))).to_equal("")  # oracle: no target
expect(assign_stmt_target_name(stmt_assign_stmt(call, x, 0))).to_equal("")  # oracle: a call target has no name
```

</details>

#### rejects COLL008 and COLL019 nodes with missing parts

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- len-call and push matchers
   - Expected: is_len_call_for(g, "g") is false
   - Expected: is_len_call_for(expr_method_call(g, "size", [], 0), "g") is false
   - Expected: is_len_call_for(expr_method_call(-1, "len", [], 0), "g") is false
   - Expected: is_push_of_global(stmt_val_decl("v", 0, -1, 0), "g") is false
   - Expected: is_push_of_global(stmt_expr_stmt(-1, 0), "g") is false
   - Expected: is_push_of_global(stmt_expr_stmt(expr_method_call(-1, "push", [], 0), 0), "g") is false
   - Expected: is_capacity_return_guard(stmt_if_stmt(-1, [], -1, 0), "g") is false
- Guard and return walkers over a statement block
   - Expected: has_bounded_push([stmt_block_stmt([guard, push], 0)], "g") is true
   - Expected: body_returns([stmt_block_stmt([stmt_return_stmt(-1, 0)], 0)]) is true
   - Expected: body_returns([stmt_if_stmt(g, [push], -1, 0)]) is false
- Push and reset collectors over partial statements and a block
   - Expected: find_pushed_globals(bad + [stmt_block_stmt([push], 0)], ["g"]) equals `["g"])  # oracle: only the block's push names a global`
   - Expected: find_reset_globals(bad_clear + [stmt_block_stmt([clear], 0)], ["g"]) equals `["g"])  # oracle: only the block's clear names a global`
- COLL019 kind matcher on partial receivers
   - Expected: index_mutation_kind(expr_method_call(-1, "push", [], 0), ["d"]) equals `0)  # oracle: no receiver`
   - Expected: index_mutation_kind(expr_method_call(expr_index(-1, g, 0), "push", [], 0), ["d"]) equals `0)  # oracle: no indexed base`
   - Expected: index_mutation_kind(expr_method_call(expr_field_access(-1, "f", 0), "push", [], 0), ["d"]) equals `0)  # oracle: no field base`
   - Expected: index_mutation_kind(expr_method_call(expr_index(call, g, 0), "push", [], 0), ["d"]) equals `0)  # oracle: an indexed call is not a dict name`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
ast_reset()
val g = expr_ident("g", 0)
val call = expr_call(expr_ident("f", 0), [], 0)
step("len-call and push matchers")
expect(is_len_call_for(g, "g")).to_equal(false)  # oracle: a name is not a call
expect(is_len_call_for(expr_method_call(g, "size", [], 0), "g")).to_equal(false)  # oracle: only len
expect(is_len_call_for(expr_method_call(-1, "len", [], 0), "g")).to_equal(false)  # oracle: no receiver
expect(is_push_of_global(stmt_val_decl("v", 0, -1, 0), "g")).to_equal(false)  # oracle: a declaration is not a push
expect(is_push_of_global(stmt_expr_stmt(-1, 0), "g")).to_equal(false)  # oracle: no expression
expect(is_push_of_global(stmt_expr_stmt(expr_method_call(-1, "push", [], 0), 0), "g")).to_equal(false)  # oracle: no receiver
expect(is_capacity_return_guard(stmt_if_stmt(-1, [], -1, 0), "g")).to_equal(false)  # oracle: no condition
step("Guard and return walkers over a statement block")
val guard = stmt_if_stmt(expr_binary(TOK_GT_EQ, expr_method_call(g, "len", [], 0), expr_int_lit(4, 0), 0), [stmt_return_stmt(-1, 0)], -1, 0)
val push = stmt_expr_stmt(expr_method_call(g, "push", [expr_int_lit(1, 0)], 0), 0)
expect(has_bounded_push([stmt_block_stmt([guard, push], 0)], "g")).to_equal(true)  # oracle: the guard dominates the push inside the block
expect(body_returns([stmt_block_stmt([stmt_return_stmt(-1, 0)], 0)])).to_equal(true)  # oracle: a return inside a block
expect(body_returns([stmt_if_stmt(g, [push], -1, 0)])).to_equal(false)  # oracle: a branch without a return
step("Push and reset collectors over partial statements and a block")
val bad = [stmt_expr_stmt(-1, 0), stmt_expr_stmt(expr_method_call(-1, "push", [], 0), 0), stmt_expr_stmt(expr_method_call(call, "push", [], 0), 0)]
expect(find_pushed_globals(bad + [stmt_block_stmt([push], 0)], ["g"])).to_equal(["g"])  # oracle: only the block's push names a global
val clear = stmt_expr_stmt(expr_method_call(g, "clear", [], 0), 0)
val bad_clear = [stmt_expr_stmt(-1, 0), stmt_expr_stmt(expr_method_call(-1, "clear", [], 0), 0), stmt_expr_stmt(expr_method_call(call, "clear", [], 0), 0)]
expect(find_reset_globals(bad_clear + [stmt_block_stmt([clear], 0)], ["g"])).to_equal(["g"])  # oracle: only the block's clear names a global
step("COLL019 kind matcher on partial receivers")
expect(index_mutation_kind(expr_method_call(-1, "push", [], 0), ["d"])).to_equal(0)  # oracle: no receiver
expect(index_mutation_kind(expr_method_call(expr_index(-1, g, 0), "push", [], 0), ["d"])).to_equal(0)  # oracle: no indexed base
expect(index_mutation_kind(expr_method_call(expr_field_access(-1, "f", 0), "push", [], 0), ["d"])).to_equal(0)  # oracle: no field base
expect(index_mutation_kind(expr_method_call(expr_index(call, g, 0), "push", [], 0), ["d"])).to_equal(0)  # oracle: an indexed call is not a dict name
```

</details>

#### walks statement blocks and partial statements in every collector

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Function walker: an empty expression statement and a block that holds a loop
   - Expected: count_code(fw, "COLL001") equals `1)  # oracle: the loop inside the block is found`
- Loop-body walker: an expression rebuild and a concat inside a block
   - Expected: count_code(lw, "COLL007") equals `1)  # oracle: the expression-form rebuild`
   - Expected: count_code(lw, "COLL001") equals `1)  # oracle: the concat one block down`
- Evidence collectors: empty names, missing initializers, blocks
   - Expected: collect_text_var_names(decls, []) equals `["t"])  # oracle: only the named text declaration counts`
   - Expected: collect_nontext_var_names([stmt_var_decl("", 7, -1, 0), stmt_block_stmt([stmt_var_decl("n", 7, -1, 0)], 0)]) equals `["n"])  # oracle: only the named typed declaration counts`
   - Expected: collect_dict_var_names([stmt_var_decl("m", 0, -1, 0), stmt_var_decl("", TYPE_DICT, -1, 0), stmt_block_stmt([stmt_var_decl("d", TYPE_DICT, -1, 0)], 0)], []) equals `["d"])  # oracle: only the named dict declaration counts`
- Builder evidence through field access and a method receiver
   - Expected: expr_names_builder(expr_field_access(x, "out_buffer", 0)) is true
   - Expected: expr_names_builder(expr_field_access(expr_call(expr_ident("make_builder", 0), [], 0), "data", 0)) is true
   - Expected: expr_names_builder(expr_method_call(expr_ident("sb_builder", 0), "get", [], 0)) is true
- COLL005 and COLL019 walkers over partial statements and a block
   - Expected: check_stmts_for_chained_filter(filters, "f").len() equals `1)  # oracle: the chain inside the block`
   - Expected: check_stmts_for_index_mutation(mutations, "f", ["d"]).len() equals `1)  # oracle: the mutation inside the block`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
ast_reset()
val x = expr_ident("x", 0)
val concat = expr_assign(expr_ident("out", 0), expr_binary(TOK_PLUS, expr_ident("out", 0), expr_array_lit([x], 0), 0), 0)
val rebuild = expr_assign(expr_ident("arr", 0), expr_slice(expr_ident("arr", 0), expr_int_lit(0, 0), expr_int_lit(1, 0), 0), 0)
val chain = expr_method_call(expr_method_call(x, "filter", [], 0), "filter", [], 0)
step("Function walker: an empty expression statement and a block that holds a loop")
val loop = expr_for_expr("x", expr_ident("xs", 0), [stmt_expr_stmt(concat, 0)], 0)
val fw = check_fn_body([stmt_expr_stmt(-1, 0), stmt_block_stmt([stmt_expr_stmt(loop, 0)], 0)], "f", [], [])
expect(count_code(fw, "COLL001")).to_equal(1)  # oracle: the loop inside the block is found
step("Loop-body walker: an expression rebuild and a concat inside a block")
val lw = check_loop_body([stmt_expr_stmt(rebuild, 0), stmt_block_stmt([stmt_expr_stmt(concat, 0)], 0)], "f", "x", [], [])
expect(count_code(lw, "COLL007")).to_equal(1)  # oracle: the expression-form rebuild
expect(count_code(lw, "COLL001")).to_equal(1)  # oracle: the concat one block down
step("Evidence collectors: empty names, missing initializers, blocks")
val decls = [stmt_val_decl("", TYPE_TEXT, -1, 0), stmt_assign_stmt(expr_call(x, [], 0), expr_string_lit("a", 0), 0), stmt_block_stmt([stmt_val_decl("t", TYPE_TEXT, -1, 0)], 0)]
expect(collect_text_var_names(decls, [])).to_equal(["t"])  # oracle: only the named text declaration counts
expect(collect_nontext_var_names([stmt_var_decl("", 7, -1, 0), stmt_block_stmt([stmt_var_decl("n", 7, -1, 0)], 0)])).to_equal(["n"])  # oracle: only the named typed declaration counts
expect(collect_dict_var_names([stmt_var_decl("m", 0, -1, 0), stmt_var_decl("", TYPE_DICT, -1, 0), stmt_block_stmt([stmt_var_decl("d", TYPE_DICT, -1, 0)], 0)], [])).to_equal(["d"])  # oracle: only the named dict declaration counts
step("Builder evidence through field access and a method receiver")
expect(expr_names_builder(expr_field_access(x, "out_buffer", 0))).to_equal(true)  # oracle: the field is named buffer
expect(expr_names_builder(expr_field_access(expr_call(expr_ident("make_builder", 0), [], 0), "data", 0))).to_equal(true)  # oracle: the base names a builder
expect(expr_names_builder(expr_method_call(expr_ident("sb_builder", 0), "get", [], 0))).to_equal(true)  # oracle: the receiver names a builder
step("COLL005 and COLL019 walkers over partial statements and a block")
val filters = [stmt_expr_stmt(-1, 0), stmt_val_decl("v", 0, -1, 0), stmt_block_stmt([stmt_val_decl("w", 0, chain, 0)], 0)]
expect(check_stmts_for_chained_filter(filters, "f").len()).to_equal(1)  # oracle: the chain inside the block
val mutation = expr_method_call(expr_index(expr_ident("d", 0), x, 0), "push", [], 0)
val mutations = [stmt_expr_stmt(-1, 0), stmt_block_stmt([stmt_expr_stmt(mutation, 0)], 0)]
expect(check_stmts_for_index_mutation(mutations, "f", ["d"]).len()).to_equal(1)  # oracle: the mutation inside the block
```

</details>

#### Shapes produced by if-val bindings and non-plus operators

<details>
<summary>Advanced: reports loop work below an if-val binding</summary>

#### reports loop work below an if-val binding

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop body whose statements sit under an if-val binding
- Expect one finding per rule
   - Expected: count_code(warnings, "COLL001") equals `1)  # oracle: the concat under the binding`
   - Expected: count_code(warnings, "COLL006") equals `1)  # oracle: the text append under the binding`
   - Expected: count_code(warnings, "COLL005") equals `1)  # oracle: the filter chain under the binding`
   - Expected: count_code(warnings, "COLL019") equals `1)  # oracle: the dict mutation under the binding`
   - Expected: count_code(warnings, "COLL008") equals `1)  # oracle: the global push under the binding`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop body whose statements sit under an if-val binding")
val code = src(["var events = []", "fn f(xs: [i64], d: {{text: [i64]}}, k: text) -> [i64]:", "    var out: [i64] = []", "    var s: text = \"\"", "    for x in xs:", "        if val v = lookup(x):", "            out = out + [v]", "            s = s + \"a\"", "            val c = xs.filter(\\y: y > 0).filter(\\y: y < 9)", "            d[k].push(v)", "            events.push(v)", "            val note: text = \"n\"", "            var m = {{}}", "    out"])
val warnings = analyze(code)
step("Expect one finding per rule")
expect(count_code(warnings, "COLL001")).to_equal(1)  # oracle: the concat under the binding
expect(count_code(warnings, "COLL006")).to_equal(1)  # oracle: the text append under the binding
expect(count_code(warnings, "COLL005")).to_equal(1)  # oracle: the filter chain under the binding
expect(count_code(warnings, "COLL019")).to_equal(1)  # oracle: the dict mutation under the binding
expect(count_code(warnings, "COLL008")).to_equal(1)  # oracle: the global push under the binding
```

</details>


</details>

#### stays silent on non-plus updates and repeated declarations

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop with -=, a non-plus declaration and a re-declared text name
   - Expected: n equals `0)  # oracle: only a self + concat grows quadratically`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop with -=, a non-plus declaration and a re-declared text name")
val n = count_of("COLL001", ["fn f(xs: [i64]):", "    val s: text = \"\"", "    val s: text = \"b\"", "    var t = \"a\"", "    var t = \"b\"", "    for x in xs:", "        x -= 1", "        var acc = acc - [x]", "        var acc2 = g() + [x]"])
expect(n).to_equal(0)  # oracle: only a self + concat grows quadratically
```

</details>

<details>
<summary>Advanced: keeps a guard nested in a loop bounding the push that follows it</summary>

#### keeps a guard nested in a loop bounding the push that follows it

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop whose guard and push sit in the loop body after other statements
   - Expected: n equals `0)  # oracle: the guard dominates the push in the same block`
- Parse a guard whose length receiver is a call
   - Expected: m equals `1)  # oracle: a call receiver is not the global`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop whose guard and push sit in the loop body after other statements")
val n = count_of("COLL008", ["var ring = []", "fn add(xs: [i64]):", "    x = 0", "    for x in xs:", "        if ring.len() >= 8:", "            return", "        val z = 1", "        f()", "        ring.len()", "        f().push(x)", "        other.push(x)", "        ring.push(x)"])
expect(n).to_equal(0)  # oracle: the guard dominates the push in the same block
step("Parse a guard whose length receiver is a call")
val m = count_of("COLL008", ["var ring = []", "fn add(x: i64):", "    if f().len() >= 8:", "        return", "    f().clear()", "    ring.push(x)"])
expect(m).to_equal(1)  # oracle: a call receiver is not the global
```

</details>


</details>

<details>
<summary>Advanced: reports a dict declared inside the loop body</summary>

#### reports a dict declared inside the loop body

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a loop that declares a dict and mutates through its index
   - Expected: count_of("COLL019", ["fn f(xs: [i64], k: text):", "    for x in xs:", "        var m = {{}}", "        m[k].push(x)"]) equals `1)  # oracle: the nested declaration is dict evidence`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Parse a loop that declares a dict and mutates through its index")
expect(count_of("COLL019", ["fn f(xs: [i64], k: text):", "    for x in xs:", "        var m = {{}}", "        m[k].push(x)"])).to_equal(1)  # oracle: the nested declaration is dict evidence
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 51 |
| Active scenarios | 51 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-008`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `5fd94fa375470f09a0343dd8f827562070cdeaca0f6b0623c23db1e5fa3af6a4`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `5fd94fa375470f09a0343dd8f827562070cdeaca0f6b0623c23db1e5fa3af6a4`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `5fd94fa375470f09a0343dd8f827562070cdeaca0f6b0623c23db1e5fa3af6a4`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/collection_patterns_lint_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/collection_patterns_lint_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/collection_patterns_lint_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
