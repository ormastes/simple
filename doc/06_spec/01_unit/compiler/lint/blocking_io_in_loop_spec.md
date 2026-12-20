# blocking_io_in_loop_spec

> Executable specification of PERF-IO-001 (`blocking_io_in_loop`), the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# blocking_io_in_loop_spec

Executable specification of PERF-IO-001 (`blocking_io_in_loop`), the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/blocking_io_in_loop_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of PERF-IO-001 (`blocking_io_in_loop`), the
synchronous-I/O-inside-a-loop lint, for compiler-tooling maintainers. Scope:
which listed file, directory, process and network calls are reported inside a
`for` / `while` body or a `while` condition, and the look-alikes that must
stay silent. Out of scope: CLI level mapping and table registration.
## Operator workflow
Run: `<seed> test test/01_unit/compiler/lint/blocking_io_in_loop_spec.spl`.
Each scenario feeds a short source text to `check_blocking_io_in_loop` and
asserts the finding count, and for positives the code, line and call name.
## Compatibility and limitations
Line-based source pattern: the callee is matched by its NAME against a short
list, so a local function shadowing a listed name is reported; whether the
call reaches the OS or a cache, and whether the trip count is small, are
unresolved, and the message says so.
## Verification guidance and troubleshooting
A failure names one contract: a listed call in a loop was missed, a call
outside a loop or a longer look-alike name fired, or the finding lost its
code, line or unresolved-facts note.

## Scenarios

### PERF-IO-001 blocking I/O inside a loop

#### Reported shapes

<details>
<summary>Advanced: reports a file read once per loop item</summary>

#### reports a file read once per loop item

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a loop that reads one file per path
   - Expected: found.len() equals `1)  # oracle: one read inside the loop`
   - Expected: found[0].code equals `"PERF-IO-001")  # oracle: the rule's pinned code`
   - Expected: found[0].line_num equals `4)  # oracle: the read sits on the fourth line`
   - Expected: found[0].message contains ``file_read(``
   - Expected: found[0].message contains `unresolved`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Feed a loop that reads one file per path")
val found = check_blocking_io_in_loop(src(["fn load(paths: [text]) -> [text]:", "    var out: [text] = []", "    for p in paths:", "        out.push(file_read(p))", "    out"]), "f.spl")
expect(found.len()).to_equal(1)  # oracle: one read inside the loop
expect(found[0].code).to_equal("PERF-IO-001")  # oracle: the rule's pinned code
expect(found[0].line_num).to_equal(4)  # oracle: the read sits on the fourth line
expect(found[0].message.contains("`file_read(`")).to_equal(true)  # oracle: the call is named
expect(found[0].message.contains("unresolved")).to_equal(true)  # oracle: the source-pattern limits are stated
```

</details>


</details>

#### reports process, shell, network, module-qualified and raw-extern calls

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed one loop body that spawns, shells, fetches and calls two raw externs
   - Expected: n equals `6)  # oracle: six lines, each with one blocking call`
   - Expected: blocking_io_call_names() contains `dir_list`
   - Expected: blocking_io_extern_prefixes().len() equals `3)  # oracle: three raw-extern families`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Feed one loop body that spawns, shells, fetches and calls two raw externs")
val n = found_in(["fn f(xs: [text]):", "    for x in xs:", "        process_run(x, [])", "        shell(x)", "        http_get(x)", "        io.file_write(x, \"\")", "        rt_file_stat(x)", "        val pid = rt_process_spawn_v2(x)"])
expect(n).to_equal(6)  # oracle: six lines, each with one blocking call
expect(blocking_io_call_names().contains("dir_list")).to_equal(true)  # oracle: directory listing is listed
expect(blocking_io_extern_prefixes().len()).to_equal(3)  # oracle: three raw-extern families
```

</details>

#### reports a blocking call in a while condition

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a loop that polls a file in its condition
   - Expected: found_in(["fn wait(p: text):", "    while not file_exists(p):", "        sleep_ms(10)"]) equals `1)  # oracle: the condition runs every iteration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Feed a loop that polls a file in its condition")
expect(found_in(["fn wait(p: text):", "    while not file_exists(p):", "        sleep_ms(10)"])).to_equal(1)  # oracle: the condition runs every iteration
```

</details>

#### Silent shapes

<details>
<summary>Advanced: stays silent outside loops, in for headers and after the loop closes</summary>

#### stays silent outside loops, in for headers and after the loop closes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a read before the loop, a listing in the for header, and a write after it
   - Expected: n equals `0)  # oracle: each call runs once`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Feed a read before the loop, a listing in the for header, and a write after it")
val n = found_in(["fn f(dir: text):", "    val text_all = file_read(dir)", "    for name in dir_list(dir):", "        print name", "    file_write(dir, text_all)", "    while true:", "        break"])
expect(n).to_equal(0)  # oracle: each call runs once
```

</details>


</details>

#### stays silent on longer names, non-calls, strings and comments, and resets per function

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed look-alike names, a name without a call, literals, comments and an open-ended raw prefix
   - Expected: n equals `0)  # oracle: no listed call is made inside a loop`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("Feed look-alike names, a name without a call, literals, comments and an open-ended raw prefix")
val n = found_in(["fn f(xs: [text]):", "    for x in xs:", "        my_file_read(x)", "        val g = file_read", "        print \"file_read(x)\"", "        # shell(x)", "        val h = rt_file_", "        val i = rt_file_x + 1", "        val j = my_rt_file_stat(x)", "fn g(p: text):", "    file_read(p)"])
expect(n).to_equal(0)  # oracle: no listed call is made inside a loop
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

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-008`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `a3e24e3f46c6bcf0d27168938ea23561d1bd73e0e86b2d33817bd7f92c4dfa95`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `a3e24e3f46c6bcf0d27168938ea23561d1bd73e0e86b2d33817bd7f92c4dfa95`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `a3e24e3f46c6bcf0d27168938ea23561d1bd73e0e86b2d33817bd7f92c4dfa95`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/lint/blocking_io_in_loop_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/blocking_io_in_loop_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/lint/blocking_io_in_loop_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/lint/blocking_io_in_loop_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
