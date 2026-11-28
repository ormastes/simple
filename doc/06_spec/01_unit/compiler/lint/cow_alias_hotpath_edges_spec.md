# PERF-COW: the shapes that must and must not count as an aliasing round trip

> Copy-on-write makes `val t = self.f ... t.push(x) ... self.f = t` quadratic, but

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 25 | 25 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# PERF-COW: the shapes that must and must not count as an aliasing round trip

Copy-on-write makes `val t = self.f ... t.push(x) ... self.f = t` quadratic, but

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/cow_alias_hotpath_edges_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Copy-on-write makes `val t = self.f ... t.push(x) ... self.f = t` quadratic, but
the same words appear in harmless code all the time. This spec pins the line
parsers behind PERF-COW-001/002/003: which declaration, mutation and store-back
spellings count, which near-misses do not, how a function header or a loop
closing resets the tracking, and how a loop-varying receiver is told apart from
a loop-invariant one.

Audience: compiler-tooling maintainers. Every scenario is a small source text
and the exact list of findings (`code@line`) the lint must report.

## Scenarios

### round trip through a local (PERF-COW-001)

#### reports a take, an in-place mutation and a store back, naming the function

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-LINT-PERF-COW
val src = "fn build(self):\n    val t = self.items\n    t.push(1)\n    self.items = t\n"
expect(codes(src)).to_equal(["PERF-COW-001@2"])
expect(first_message(src)).to_contain("in `build`")
```

</details>

#### accepts a type annotation, var, and every mutating method

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for call in ["t.push(1)", "t.set(0, 1)", "t.insert(0, 1)", "t.add(1)", "t.append(1)", "t.remove(0)"]:
    val src = "fn f(self):\n    var t: [i64] = self.items\n    " + call + "\n    self.items = t\n"
    expect(codes(src)).to_equal(["PERF-COW-001@2"])
```

</details>

#### treats an indexed assignment as a mutation but a comparison as a read

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val write = "fn f(self):\n    val t = self.items\n    t[0] = 5\n    self.items = t\n"
expect(codes(write)).to_equal(["PERF-COW-001@2"])
val read = "fn f(self):\n    val t = self.items\n    val a = t[0] == 5\n    self.items = t\n"
expect(codes(read)).to_equal([])
val no_close = "fn f(self):\n    val t = self.items\n    t[0\n    self.items = t\n"
expect(codes(no_close)).to_equal([])
```

</details>

#### needs a whole-word local: a longer name or a field of another object does not count

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val longer = "fn f(self):\n    val t = self.items\n    xt.push(1)\n    self.items = t\n"
expect(codes(longer)).to_equal([])
val dotted = "fn f(self):\n    val t = self.items\n    other.t.push(1)\n    self.items = t\n"
expect(codes(dotted)).to_equal([])
val later = "fn f(self):\n    val t = self.items\n    xt.push(1)\n    t.push(2)\n    self.items = t\n"
expect(codes(later)).to_equal(["PERF-COW-001@2"])
```

</details>

#### does not report when nothing is mutated or the store goes to another field or name

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(codes("fn f(self):\n    val t = self.items\n    self.items = t\n")).to_equal([])
expect(codes("fn f(self):\n    val t = self.items\n    t.push(1)\n    self.other = t\n")).to_equal([])
expect(codes("fn f(self):\n    val t = self.items\n    t.push(1)\n    self.items = u\n")).to_equal([])
expect(codes("fn f(self):\n    val t = self.items\n    t.push(1)\n    self.items = t.len()\n")).to_equal([])
```

</details>

#### only takes a bare field, not a chain, a call or a plain local

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for rhs in ["self.items.clone()", "self.a.b", "self.items[0]", "other.items", "self.", "self.1"]:
    val src = "fn f(self):\n    val t = " + rhs + "\n    t.push(1)\n    self.items = t\n"
    expect(codes(src)).to_equal([])
expect(codes("fn f(self):\n    t = self.items\n    t.push(1)\n    self.items = t\n")).to_equal([])
expect(codes("fn f(self):\n    val t\n    t.push(1)\n    self.items = t\n")).to_equal([])
```

</details>

#### forgets a take at the next function header of any kind

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for header in ["fn g(self):", "me g(self):", "pub fn g(self):", "pub me g(self):", "static fn g():", "pub static fn g():"]:
    val src = "fn f(self):\n    val t = self.items\n    t.push(1)\n" + header + "\n    self.items = t\n"
    expect(codes(src)).to_equal([])
```

</details>

#### names the declared function for each header spelling

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for pair in [["pub fn alpha(self):", "alpha"], ["me beta(self):", "beta"], ["pub me gamma(self):", "gamma"],
        ["static fn delta():", "delta"], ["pub static fn eps():", "eps"]]:
    val src = pair[0] + "\n    val t = self.items\n    t.push(1)\n    self.items = t\n"
    expect(first_message(src)).to_contain("in `" + pair[1] + "`")
```

</details>

#### reports a second round trip of the same local only once per store

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = "fn f(self):\n    val t = self.items\n    t.push(1)\n    self.items = t\n    self.items = t\n"
expect(codes(src)).to_equal(["PERF-COW-001@2"])
```

</details>

#### ignores a trailing comment and a mutation hidden in a comment or after a quote

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val commented = "fn f(self):\n    val t = self.items # take\n    t.push(1) # mutate\n    self.items = t # store\n"
expect(codes(commented)).to_equal(["PERF-COW-001@2"])
val hidden = "fn f(self):\n    val t = self.items\n    # t.push(1)\n    self.items = t\n"
expect(codes(hidden)).to_equal([])
val in_string = "fn f(self):\n    val t = self.items\n    val s = \"# not a comment\"\n    t.push(1)\n    self.items = t\n"
expect(codes(in_string)).to_equal(["PERF-COW-001@2"])
val escaped = "fn f(self):\n    val t = self.items\n    val s = \"a\\\\\" # tail\n    t.push(1)\n    self.items = t\n"
expect(codes(escaped)).to_equal(["PERF-COW-001@2"])
```

</details>

### by-value helper store back (PERF-COW-002)

#### reports a field passed to a helper and assigned back

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(codes("fn f(self):\n    self.xs = helper(self.xs, 1)\n")).to_equal(["PERF-COW-002@2"])
expect(codes("fn f(self):\n    self.xs = util.helper(self.xs)\n")).to_equal(["PERF-COW-002@2"])
```

</details>

#### does not report a different field, another argument, a non-call or an odd callee

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(codes("fn f(self):\n    self.xs = helper(self.ys, 1)\n")).to_equal([])
expect(codes("fn f(self):\n    self.xs = helper(other, 1)\n")).to_equal([])
expect(codes("fn f(self):\n    self.xs = self.xs\n")).to_equal([])
expect(codes("fn f(self):\n    self.xs = (self.xs)\n")).to_equal([])
expect(codes("fn f(self):\n    self.xs = a b(self.xs)\n")).to_equal([])
expect(codes("fn f(self):\n    self.xs helper(self.xs)\n")).to_equal([])
expect(codes("fn f(self):\n    self. = helper(self.xs)\n")).to_equal([])
expect(codes("fn f(self):\n    other.xs = helper(self.xs)\n")).to_equal([])
```

</details>

### keys and values in a loop (PERF-COW-003)

<details>
<summary>Advanced: reports a loop-invariant receiver for keys, values, and whichever comes first</summary>

#### reports a loop-invariant receiver for keys, values, and whichever comes first

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val keys = "fn f(self):\n    for i in 0..3:\n        val k = self.table.keys()\n"
expect(codes(keys)).to_equal(["PERF-COW-003@3"])
val values = "fn f(self):\n    while go:\n        use(self.table.values())\n"
expect(codes(values)).to_equal(["PERF-COW-003@3"])
val both = "fn f(self):\n    for i in 0..3:\n        use(table.values(), table.keys())\n"
expect(codes(both)).to_equal(["PERF-COW-003@3"])
```

</details>


</details>

<details>
<summary>Advanced: does not report outside a loop or after the loop closes</summary>

#### does not report outside a loop or after the loop closes

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(codes("fn f(self):\n    val k = self.table.keys()\n")).to_equal([])
expect(codes("fn f(self):\n    for i in 0..3:\n        pass\n    val k = self.table.keys()\n")).to_equal([])
```

</details>


</details>

#### does not report a receiver bound by the for pattern or inside the body

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val bound = "fn f(self):\n    for (a, b) in pairs:\n        val k = a.keys()\n        val v = b.values()\n"
expect(codes(bound)).to_equal([])
val local = "fn f(self):\n    for i in 0..3:\n        val inner = make(i)\n        use(inner.keys())\n"
expect(codes(local)).to_equal([])
val mixed = "fn f(self):\n    for 1 in 0..3:\n        use(x.keys())\n"
expect(codes(mixed)).to_equal(["PERF-COW-003@3"])
```

</details>

<details>
<summary>Advanced: forgets loop-bound names once their loop closes, but keeps a sibling of the loop</summary>

#### forgets loop-bound names once their loop closes, but keeps a sibling of the loop

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val closed = "fn f(self):\n    for a in xs:\n        pass\n    for b in ys:\n        use(a.keys())\n"
expect(codes(closed)).to_equal(["PERF-COW-003@5"])
val sibling = "fn f(self):\n    val inv = make()\n    for b in ys:\n        use(inv.keys())\n"
expect(codes(sibling)).to_equal(["PERF-COW-003@4"])
val declared_outside = "fn f(self):\n    while go:\n        val inner = make()\n    use(inner.keys())\n"
expect(codes(declared_outside)).to_equal([])
```

</details>


</details>

<details>
<summary>Advanced: keeps an enclosing loop's bindings while an inner loop closes</summary>

#### keeps an enclosing loop's bindings while an inner loop closes

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = "fn f(self):\n    for a in xs:\n        for b in ys:\n            pass\n        use(a.keys())\n"
expect(codes(src)).to_equal([])
```

</details>


</details>

#### treats a whitespace-only line as part of the body and skips comment lines

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = "fn f(self):\n    for a in xs:\n   \n        # self.t.keys()\n        use(self.t.keys())\n"
expect(codes(src)).to_equal(["PERF-COW-003@5"])
```

</details>

#### reads a header that does not end in a colon as an ordinary line

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = "fn f(self):\n    for a in xs\n        use(self.t.keys())\n"
expect(codes(src)).to_equal([])
```

</details>

#### cuts the receiver root at the start of an index or member chain

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(codes("fn f(self):\n    for a in xs:\n        use(cfg[0].inner.keys())\n")).to_equal(["PERF-COW-003@3"])
expect(codes("fn f(self):\n    for a in xs:\n        use(.keys())\n")).to_equal([])
```

</details>

### rule adapter

#### turns each finding into a warning-level static finding and names itself

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val unit = LintUnit(path: "t.spl", content: "fn f(self):\n    self.xs = helper(self.xs)\n")
val rule = cow_alias_hotpath_lint_rule()
expect(rule.rule_id).to_equal("cow_alias_hotpath")
val out = rule.check(LintParamsV1.defaults(), unit)
expect(out.len()).to_equal(1)
expect(out[0].code).to_equal("PERF-COW-002")
```

</details>

### remaining parser edges

#### reads an indexed local that is not assigned as a read

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = "fn f(self):\n    val t = self.items\n    val a = t[0] + 1\n    self.items = t\n"
expect(codes(src)).to_equal([])
```

</details>

<details>
<summary>Advanced: accepts a tab-indented loop body and a field name next to a symbol</summary>

#### accepts a tab-indented loop body and a field name next to a symbol

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = "fn f(self):\n\tfor a in xs:\n\t\tuse(self.t.keys())\n"
expect(codes(src)).to_equal(["PERF-COW-003@3"])
expect(codes("fn f(self):\n    val t = self.items{\n    t.push(1)\n    self.items = t\n")).to_equal([])
```

</details>


</details>

#### handles for headers that bind nothing usable

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(codes("fn f(self):\n    for x:\n        use(self.t.keys())\n")).to_equal(["PERF-COW-003@3"])
expect(codes("fn f(self):\n    for (a, ) in xs:\n        use(self.t.keys())\n")).to_equal(["PERF-COW-003@3"])
expect(codes("fn f(self):\n    for a.b in xs:\n        use(a.keys())\n")).to_equal(["PERF-COW-003@3"])
```

</details>

#### picks the first call on the line and a receiver that starts the line

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(codes("fn f(self):\n    for a in xs:\n        use(t.keys(), t.values())\n")).to_equal(["PERF-COW-003@3"])
expect(codes("fn f(self):\n    for a in xs:\n        tbl.keys()\n")).to_equal(["PERF-COW-003@3"])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 25 |
| Active scenarios | 25 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-LINT-PERF-COW`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `9ec2f5149164333567638a1426c7ad7e144e37dc91b522c043ea87ae8ab99729`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `9ec2f5149164333567638a1426c7ad7e144e37dc91b522c043ea87ae8ab99729`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `9ec2f5149164333567638a1426c7ad7e144e37dc91b522c043ea87ae8ab99729`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **86/100**; effective score: **86/100**; blockers: **0**.

SSpec documentization score: 86/100
source: 01_unit/compiler/lint/cow_alias_hotpath_edges_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/cow_alias_hotpath_edges_spec.md (current)
findings: 9 blockers: 0
  narrative=100 structure=60 oracle=90
  traceability=100 evidence=100 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/lint/cow_alias_hotpath_edges_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/compiler/lint/cow_alias_hotpath_edges_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/lint/cow_alias_hotpath_edges_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/lint/cow_alias_hotpath_edges_spec.spl:35:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'reports a take, an in-place mutation and a store back, naming the function' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/lint/cow_alias_hotpath_edges_spec.spl:41:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'accepts a type annotation, var, and every mutating method' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/lint/cow_alias_hotpath_edges_spec.spl:46:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'treats an indexed assignment as a mutation but a comparison as a read' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/lint/cow_alias_hotpath_edges_spec.spl:54:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'needs a whole-word local: a longer name or a field of another object does not count' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/01_unit/compiler/lint/cow_alias_hotpath_edges_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/lint/cow_alias_hotpath_edges_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
