# node_view_walk_spec

> Executable spec of the NodeView walk, the snapshot-bound AST views that feed the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# node_view_walk_spec

Executable spec of the NodeView walk, the snapshot-bound AST views that feed the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/tools/fix/node_view_walk_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the NodeView walk, the snapshot-bound AST views that feed the
shared source-edit core, for the maintainers of
`src/compiler/90.tools/fix/node_view_walk.spl` and its `simple fix`, LSP code
action, and closure-refactor consumers (design:
`doc/05_design/app/lsp/closure_refactor.md` section 2). The walker is the only
consumer of the AST pool; producers and user closures match on NodeView. The
scenarios pin the fields each view kind exposes (owner, params, header offsets,
return type text, receiver, name span, argument text, indent, unsafe flag),
exact byte offsets after non-ASCII text, the record codec round trip, nested
call visiting, and the parse-failure answer.

## Operator workflow
Run `simple test test/01_unit/compiler/tools/fix/node_view_walk_spec.spl`. All
inputs are in-memory source snapshots built with `source_snapshot` (the demo
`Stack` source in `SRC` plus small inline sources), so no file or compiler
state outside the parser is needed.

## Compatibility and limitations
Offsets are byte offsets into the snapshot text, matching the edit core; they
are not character columns. The spec covers fn_decl, method_call, call, index,
nil_lit, and return views only; other view kinds are outside this contract.

## Verification guidance and troubleshooting
A header-offset or name-span failure means a view points at the wrong bytes of
the snapshot. An unsafe-flag failure means index or call views were attributed
to the wrong block. A non-ASCII failure means character and byte offsets were
mixed. A codec failure means a view field is lost on encode or decode. A nested
call failure means an argument-owned call was skipped.

## Scenarios

### node_view_walk

#### exposes fn decls with owner, params, header offsets and declared return type text

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect node views for the Stack source and read the fn_decl views for first, last, and use_it
   - Expected: first.owner equals `Stack`
   - Expected: first.owner_type_params equals `T`
   - Expected: first.ret_type equals ``
   - Expected: SRC.slice(first.name_start, first.name_end) equals `first`
   - Expected: SRC[first.header_end] equals `:`
   - Expected: SRC[first.args_end] equals `)`
   - Expected: first.module_path equals `app.demo.stack`
   - Expected: last.ret_type equals `T?`
   - Expected: use_it.params equals `s`
   - Expected: use_it.ret_type equals `i64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Collect node views for the Stack source and read the fn_decl views for first, last, and use_it")
val first = first_named("fn_decl", "first").unwrap()
expect(first.owner).to_equal("Stack")
expect(first.owner_type_params).to_equal("T")
expect(first.ret_type).to_equal("")
expect(SRC.slice(first.name_start, first.name_end)).to_equal("first")
expect(SRC[first.header_end]).to_equal(":")
expect(SRC[first.args_end]).to_equal(")")
expect(first.module_path).to_equal("app.demo.stack")
val last = first_named("fn_decl", "last").unwrap()
expect(last.ret_type).to_equal("T?")
val use_it = first_named("fn_decl", "use_it").unwrap()
expect(use_it.params).to_equal("s")
expect(use_it.ret_type).to_equal("i64")
```

</details>

#### exposes method calls with receiver, name span and argument span

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Read the method_call view for s.first() and slice its name and statement spans from the source
   - Expected: call.receiver equals `s`
   - Expected: SRC.slice(call.name_start, call.name_end) equals `first`
   - Expected: call.args_text equals ``
   - Expected: call.indent equals `    `
   - Expected: SRC.slice(call.stmt_start, call.stmt_start + 12) equals `    val a = `


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Read the method_call view for s.first() and slice its name and statement spans from the source")
val call = first_named("method_call", "first").unwrap()
expect(call.receiver).to_equal("s")
expect(SRC.slice(call.name_start, call.name_end)).to_equal("first")
expect(call.args_text).to_equal("")
expect(call.indent).to_equal("    ")
expect(SRC.slice(call.stmt_start, call.stmt_start + 12)).to_equal("    val a = ")
```

</details>

#### marks nodes inside unsafe: and exposes index receivers

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Read the get_unchecked call and every index view, counting the views inside unsafe
   - Expected: gu.in_unsafe is true
   - Expected: gu.args_text equals `items.len() - 1`
   - Expected: safe_count equals `2)  # oracle: the demo source indexes twice in safe code, items[0] and s.item... (full value in folded executable source)`
   - Expected: unsafe_count equals `0)  # oracle: the unsafe block only calls get_unchecked and holds no index ex... (full value in folded executable source)`
   - Expected: idx.receiver equals `s.items`
   - Expected: idx.args_text equals `2`
   - Expected: idx.text equals `s.items[2]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Read the get_unchecked call and every index view, counting the views inside unsafe")
val gu = first_named("method_call", "get_unchecked").unwrap()
expect(gu.in_unsafe).to_equal(true)
expect(gu.args_text).to_equal("items.len() - 1")
var unsafe_count = 0
var safe_count = 0
for v in views_of("index"):
    if v.in_unsafe:
        unsafe_count = unsafe_count + 1
    else:
        safe_count = safe_count + 1
expect(safe_count).to_equal(2)  # oracle: the demo source indexes twice in safe code, items[0] and s.items[2]
expect(unsafe_count).to_equal(0)  # oracle: the unsafe block only calls get_unchecked and holds no index expression
val idx = views_of("index")[1]
expect(idx.receiver).to_equal("s.items")
expect(idx.args_text).to_equal("2")
expect(idx.text).to_equal("s.items[2]")
```

</details>

#### exposes nil literals and return statements

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Count the nil literal and return views in the demo source
   - Expected: views_of("nil_lit").len() equals `1)  # oracle: the demo source has a single return nil`
   - Expected: views_of("return").len() equals `1)  # oracle: the demo source has a single return statement`
   - Expected: views_of("nil_lit")[0].text equals `nil`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Count the nil literal and return views in the demo source")
expect(views_of("nil_lit").len()).to_equal(1)  # oracle: the demo source has a single return nil
expect(views_of("return").len()).to_equal(1)  # oracle: the demo source has a single return statement
expect(views_of("nil_lit")[0].text).to_equal("nil")
```

</details>

#### round-trips a view through the record codec

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Encode a fn_decl view to its record form and decode it back
   - Expected: back.name equals `first`
   - Expected: back.text equals `v.text`
   - Expected: back.header_end equals `v.header_end`
   - Expected: back.version equals `v.version`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Encode a fn_decl view to its record form and decode it back")
val v = first_named("fn_decl", "first").unwrap()
val back = node_view_decode(node_view_encode(v)).unwrap()
expect(back.name).to_equal("first")
expect(back.text).to_equal(v.text)
expect(back.header_end).to_equal(v.header_end)
expect(back.version).to_equal(v.version)
```

</details>

#### keeps byte offsets exact after non-ASCII text

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect views for a source with non-ASCII text and read the index view byte offsets
   - Expected: view.text equals `xs[1]`
   - Expected: src.slice(view.start, view.end) equals `xs[1]`
   - Expected: view.args_text equals `1`
   - Expected: view.indent equals `    `
   - Expected: view.col equals `5)  # oracle: columns are 1-based and xs[1] follows four spaces of indent, so... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Collect views for a source with non-ASCII text and read the index view byte offsets")
val src = "# café — comment\nfn f(xs: [i64]):\n    val s = \"héllo\"\n    xs[1]\n"
val snap = source_snapshot("u.spl", src)
var idx: NodeView? = nil
match collect_node_views(snap):
    case Ok(views):
        for v in views:
            if v.kind == "index": idx = Some(v)
    case Err(_):
        val _ = 0
val view = idx.unwrap()
expect(view.text).to_equal("xs[1]")
expect(src.slice(view.start, view.end)).to_equal("xs[1]")
expect(view.args_text).to_equal("1")
expect(view.indent).to_equal("    ")
expect(view.col).to_equal(5)  # oracle: columns are 1-based and xs[1] follows four spaces of indent, so it starts at column 5
```

</details>

#### visits calls nested in another call's arguments

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect views for a call nested in another call's arguments and read both call views
   - Expected: call_count equals `2)  # oracle: str(...) and its nested int(x) are the only two calls in the so... (full value in folded executable source)`
   - Expected: outer.unwrap().args_text equals `int(x) + 1`
   - Expected: inner.unwrap().args_text equals `x`
   - Expected: src.slice(outer.unwrap().name_start, outer.unwrap().name_end) equals `str`
   - Expected: src.slice(inner.unwrap().name_start, inner.unwrap().name_end) equals `int`
   - Expected: inner.unwrap().text equals `int(x)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Collect views for a call nested in another call's arguments and read both call views")
val src = "fn f(x: i64) -> text:\n    str(int(x) + 1)\n"
val views = collect_node_views(source_snapshot("nested.spl", src)).unwrap()
var outer: NodeView? = nil
var inner: NodeView? = nil
var call_count = 0
for view in views:
    if view.kind == "call":
        call_count += 1
        if view.name == "str": outer = Some(view)
        elif view.name == "int": inner = Some(view)
expect(call_count).to_equal(2)  # oracle: str(...) and its nested int(x) are the only two calls in the source
expect(outer.unwrap().args_text).to_equal("int(x) + 1")
expect(inner.unwrap().args_text).to_equal("x")
expect(src.slice(outer.unwrap().name_start, outer.unwrap().name_end)).to_equal("str")
expect(src.slice(inner.unwrap().name_start, inner.unwrap().name_end)).to_equal("int")
expect(inner.unwrap().text).to_equal("int(x)")
```

</details>

#### anchors nested callees across the doc's unmatched-site class shapes

- nested class shapes
   - Expected: src.slice(v.name_start, v.name_end) equals `int`
   - Expected: int_count equals `5`
   - Expected: idx_int.unwrap().args_text equals `i`
   - Expected: m.args_text equals `int(x)`
   - Expected: m_int.unwrap().name equals `int`
   - Expected: wrap.args_text equals `deep(x)`
   - Expected: deep.text equals `deep(x)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 47 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# closure_views_miss_calls_nested_in_call_args_2026_11_07 — the LSP audit
# had to sed the 13 `int(text)` sites nested in call args by hand; every
# one of these shapes must yield an anchored, rename-ready call view.
step("nested class shapes")
val src = "fn f(x: i64) -> text:\n    str(int(x) + 1)\n\nfn g(xs: [i64], i: i64) -> i64:\n    xs[int(i)]\n\nclass C:\n    fn m(self, v: i64):\n        pass\n\nfn h(c: C, x: i64):\n    c.m(int(x))\n\nfn k(a: i64, b: i64) -> text:\n    str(int(a)) + str(int(b))\n\nfn n(x: i64) -> i64:\n    wrap(deep(x))\n"
var all: [NodeView] = []
match collect_node_views(source_snapshot("src/app/demo/nested_calls.spl", src)):
    case Ok(views): all = views
    case Err(_): val _ = 0
var int_count = 0
for v in all:
    if v.kind == "call" and v.name == "int":
        int_count += 1
        expect(src.slice(v.name_start, v.name_end)).to_equal("int")
expect(int_count).to_equal(5)
# index-bracket arg: xs[int(i)]
var idx_int: NodeView? = nil
for v in all:
    if v.kind == "call" and v.text == "int(i)": idx_int = Some(v)
expect(idx_int.unwrap().args_text).to_equal("i")
# method-call arg: c.m(int(x))
val m = first_named_in(all, "method_call", "m").unwrap()
expect(m.args_text).to_equal("int(x)")
var m_int: NodeView? = nil
for v in all:
    if v.kind == "call" and v.text == "int(x)" and v.parent_kind == "method_call": m_int = Some(v)
expect(m_int.unwrap().name).to_equal("int")
var pos_str_a = -1
var pos_int_a = -1
var pos_str_b = -1
var pos_int_b = -1
var i = 0
while i < all.len():
    val v = all[i]
    if v.kind == "call" and v.text == "str(int(a))": pos_str_a = i
    if v.kind == "call" and v.text == "int(a)": pos_int_a = i
    if v.kind == "call" and v.text == "str(int(b))": pos_str_b = i
    if v.kind == "call" and v.text == "int(b)": pos_int_b = i
    i += 1
expect(pos_str_a).to_be_less_than(pos_int_a)
expect(pos_int_a).to_be_less_than(pos_str_b)
expect(pos_str_b).to_be_less_than(pos_int_b)
# direct arg: wrap(deep(x)) — outer before inner, both anchored
val wrap = first_named_in(all, "call", "wrap").unwrap()
val deep = first_named_in(all, "call", "deep").unwrap()
expect(wrap.args_text).to_equal("deep(x)")
expect(deep.text).to_equal("deep(x)")
```

</details>

#### reports parse failure instead of views

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse a broken and a valid source and resolve a stdlib file path to its module path
   - Expected: source_parses("x.spl", "fn broken(:\n") is false
   - Expected: source_parses("x.spl", "fn ok():\n    1\n") is true
   - Expected: module_path_for_file("src/lib/nogc_sync_mut/glob.spl") equals `std.glob`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Parse a broken and a valid source and resolve a stdlib file path to its module path")
expect(source_parses("x.spl", "fn broken(:\n")).to_equal(false)
expect(source_parses("x.spl", "fn ok():\n    1\n")).to_equal(true)
expect(module_path_for_file("src/lib/nogc_sync_mut/glob.spl")).to_equal("std.glob")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `1f37af38b0317cd32135e92a2ecf993d98002ec865095261e46ca1584c52ba83`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `1f37af38b0317cd32135e92a2ecf993d98002ec865095261e46ca1584c52ba83`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `1f37af38b0317cd32135e92a2ecf993d98002ec865095261e46ca1584c52ba83`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **92/100**; effective score: **92/100**; blockers: **0**.

SSpec documentization score: 92/100
source: 01_unit/compiler/tools/fix/node_view_walk_spec.spl
mirror: doc/06_spec/01_unit/compiler/tools/fix/node_view_walk_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=90
  traceability=100 evidence=75 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/tools/fix/node_view_walk_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/tools/fix/node_view_walk_spec.spl:179:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'anchors nested callees across the doc's unmatched-site class shapes' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/tools/fix/node_view_walk_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/tools/fix/node_view_walk_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
