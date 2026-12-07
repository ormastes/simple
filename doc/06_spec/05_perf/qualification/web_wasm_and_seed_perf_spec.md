# Web/WASM and Rust Seed Performance Qualification (PERF-Q5B-WEB-SEED)

> Qualification spec for Lane 7 (`PERF-Q5B-WEB-SEED`): verifies the pure-Simple

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Web/WASM and Rust Seed Performance Qualification (PERF-Q5B-WEB-SEED)

Qualification spec for Lane 7 (`PERF-Q5B-WEB-SEED`): verifies the pure-Simple

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | N/A |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/05_perf/qualification/web_wasm_and_seed_perf_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Qualification spec for Lane 7 (`PERF-Q5B-WEB-SEED`): verifies the pure-Simple
DOM bridge attribute/stack optimizations, the WASM superinstruction/linear-memory
fill optimizations, and the Rust seed `mir_inline` / `function_exec` writeback
short-circuit contracts alongside functional parity and scaling checks.

## Operator workflow

1. Run `SIMPLE_LIB=src bin/simple test test/05_perf/qualification/web_wasm_and_seed_perf_spec.spl --mode=interpreter`.
2. Verify all source contract, correctness, and scaling assertions pass with zero stubs.

## Scenarios

### PERF-Q5B-WEB-SEED: Pure-Simple DOM Bridge

#### removes dead nodes array, O(N) stack slice, and per-char attribute slices

- Read dom_bridge.spl source and verify optimization contracts


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read dom_bridge.spl source and verify optimization contracts")
val src = file_read("src/app/ui.browser/dom_bridge.spl")
expect(src.contains("var nodes: [DomNode]")).to_be(false)
expect(src.contains("stack = stack[0:stack.len() - 1]")).to_be(false)
expect(src.contains("stack.pop()")).to_be(true)
expect(src.contains("tag_content.byte_at(")).to_be(true)
expect(src.contains("attr_text[i:i + 1]")).to_be(false)
```

</details>

#### parses quoted, single-quoted, unquoted, UTF-8, and boolean attributes accurately

- Convert multi-attribute HTML with nested and void elements
   - Expected: dom.elements.len() equals `3`
   - Expected: dom.elements[0].tag_name equals `section`
   - Expected: dom.elements[0].get_attr("id") equals `main`
   - Expected: dom.elements[0].get_attr("data-info") equals `a b`
   - Expected: dom.elements[0].get_attr("role") equals `banner`
   - Expected: dom.elements[0].get_attr("title") equals `café`
   - Expected: dom.elements[0].get_attr("hidden") equals ``
   - Expected: dom.elements[1].tag_name equals `br`
   - Expected: dom.elements[2].tag_name equals `span`
   - Expected: dom.text_nodes.len() equals `1`
   - Expected: dom.text_nodes[0].data equals `Hello`
   - Expected: dom.css_rules.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Convert multi-attribute HTML with nested and void elements")
val html = "<section id=\"main\" data-info='a b' role=banner title=\"café\" hidden><br><span class=\"leaf\">Hello</span></section>"
var bridge = DomBridge.new()
val dom = bridge.html_to_dom(html, ".leaf { color: blue; }")
expect(dom.elements.len()).to_equal(3)
expect(dom.elements[0].tag_name).to_equal("section")
expect(dom.elements[0].get_attr("id")).to_equal("main")
expect(dom.elements[0].get_attr("data-info")).to_equal("a b")
expect(dom.elements[0].get_attr("role")).to_equal("banner")
expect(dom.elements[0].get_attr("title")).to_equal("café")
expect(dom.elements[0].get_attr("hidden")).to_equal("")
expect(dom.elements[1].tag_name).to_equal("br")
expect(dom.elements[2].tag_name).to_equal("span")
expect(dom.text_nodes.len()).to_equal(1)
expect(dom.text_nodes[0].data).to_equal("Hello")
expect(dom.css_rules.len()).to_equal(1)
```

</details>

#### scales linearly on multi-tag DOM parsing from N to 2N

- Benchmark N=100 and 2N=200 attributed HTML elements
   - Expected: d1.elements.len() equals `100`
   - Expected: d2.elements.len() equals `200`
   - Expected: d2.elements[199].get_attr("data-kind") equals `card`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Benchmark N=100 and 2N=200 attributed HTML elements")
val html_small = q5b_build_html(100)
val html_large = q5b_build_html(200)
var b1 = DomBridge.new()
val t0 = time_now_unix_micros()
val d1 = b1.html_to_dom(html_small, "")
val us_small = time_now_unix_micros() - t0

var b2 = DomBridge.new()
val t1 = time_now_unix_micros()
val d2 = b2.html_to_dom(html_large, "")
val us_large = time_now_unix_micros() - t1

expect(d1.elements.len()).to_equal(100)
expect(d2.elements.len()).to_equal(200)
expect(d2.elements[199].get_attr("data-kind")).to_equal("card")
expect(us_large).to_be_less_than(us_small * 4 + 20000)
```

</details>

### PERF-Q5B-WEB-SEED: Pure-Simple WASM Engine

#### removes duplicate step-budget checks in superinstructions and uses bulk memory fill/grow

- Read wasm_exec.spl and verify dispatch and memory optimization contracts


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read wasm_exec.spl and verify dispatch and memory optimization contracts")
val src = file_read("src/lib/nogc_sync_mut/js/wasm/wasm_exec.spl")
expect(src.contains("if steps + 2 > max_steps:")).to_be(false)
expect(src.contains("if steps + 3 > max_steps:")).to_be(false)
expect(src.contains("mem.fill_span(d, n, v)")).to_be(true)
expect(src.contains("words.fill_span(")).to_be(true)
expect(src.contains("[0u8; new_pages * WASM_PAGE_SIZE]")).to_be(true)
```

</details>

#### keeps mem_words coherent across unaligned and large memory.fill and memory.grow

- Instantiate M2_MEMORY_HEX and verify unaligned + aligned memory.fill
   - Expected: m.error equals ``
   - Expected: wasm_instance_initialize(inst) equals ``
   - Expected: wasm_invoke(inst, fill_idx, [5, 0x5A, 4103]) equals `WASM_STATUS_OK`
   - Expected: wasm_invoke(inst, l64_idx, [8]) equals `WASM_STATUS_OK`
   - Expected: inst.results[0] equals `6510615555426900570`
   - Expected: wasm_invoke(inst, l32_idx, [4096]) equals `WASM_STATUS_OK`
   - Expected: inst.results[0] equals `1515870810`
   - Expected: wasm_invoke(inst, l32_idx, [0]) equals `WASM_STATUS_OK`
   - Expected: inst.results[0] equals `0`
   - Expected: wasm_invoke(inst, l32_idx, [4]) equals `WASM_STATUS_OK`
   - Expected: inst.results[0] equals `1515870720`
- Verify memory.grow preserves existing bytes and traps on OOB fill
   - Expected: wasm_invoke(inst, grow_idx, [1]) equals `WASM_STATUS_OK`
   - Expected: inst.results[0] equals `1`
   - Expected: wasm_invoke(inst, l64_idx, [8]) equals `WASM_STATUS_OK`
   - Expected: inst.results[0] equals `6510615555426900570`
   - Expected: wasm_invoke(inst, fill_idx, [65536, 0xAA, 1024]) equals `WASM_STATUS_OK`
   - Expected: wasm_invoke(inst, l32_idx, [65536]) equals `WASM_STATUS_OK`
   - Expected: inst.results[0] equals `-1431655766`
   - Expected: wasm_invoke(inst, fill_idx, [131070, 0x11, 8]) equals `WASM_STATUS_TRAP`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Instantiate M2_MEMORY_HEX and verify unaligned + aligned memory.fill")
val m = wasm_decode_module(wasm_hex_to_bytes(Q5B_M2_MEMORY_HEX))
expect(m.error).to_equal("")
var inst = wasm_instance_new(m)
expect(wasm_instance_initialize(inst)).to_equal("")
val fill_idx = m.export_index("memfill", 0)
val l32_idx = m.export_index("load32", 0)
val l64_idx = m.export_index("load64", 0)
val grow_idx = m.export_index("memgrow", 0)

# Fill 4103 bytes starting at unaligned offset 5 with 0x5A (spans partial head, 512 full words, partial tail)
expect(wasm_invoke(inst, fill_idx, [5, 0x5A, 4103])).to_equal(WASM_STATUS_OK)
expect(wasm_invoke(inst, l64_idx, [8])).to_equal(WASM_STATUS_OK)
expect(inst.results[0]).to_equal(6510615555426900570)
expect(wasm_invoke(inst, l32_idx, [4096])).to_equal(WASM_STATUS_OK)
expect(inst.results[0]).to_equal(1515870810)
# Bytes 0..4 remain zero, bytes 5..7 are 0x5A => little-endian 0x5A5A5A00 at word 0..3? byte0=0,byte5=5A => load32(0)=0, load32(4)=0x5A5A5A00=1515870720
expect(wasm_invoke(inst, l32_idx, [0])).to_equal(WASM_STATUS_OK)
expect(inst.results[0]).to_equal(0)
expect(wasm_invoke(inst, l32_idx, [4])).to_equal(WASM_STATUS_OK)
expect(inst.results[0]).to_equal(1515870720)

step("Verify memory.grow preserves existing bytes and traps on OOB fill")
expect(wasm_invoke(inst, grow_idx, [1])).to_equal(WASM_STATUS_OK)
expect(inst.results[0]).to_equal(1)
expect(wasm_invoke(inst, l64_idx, [8])).to_equal(WASM_STATUS_OK)
expect(inst.results[0]).to_equal(6510615555426900570)
expect(wasm_invoke(inst, fill_idx, [65536, 0xAA, 1024])).to_equal(WASM_STATUS_OK)
expect(wasm_invoke(inst, l32_idx, [65536])).to_equal(WASM_STATUS_OK)
expect(inst.results[0]).to_equal(-1431655766)
expect(wasm_invoke(inst, fill_idx, [131070, 0x11, 8])).to_equal(WASM_STATUS_TRAP)
```

</details>

<details>
<summary>Advanced: preserves exact step accounting for superinstruction loops</summary>

#### preserves exact step accounting for superinstruction loops

- Invoke loop_sum with exact and tight max_steps budgets
   - Expected: wasm_instance_initialize(inst_ok) equals ``
   - Expected: wasm_invoke(inst_ok, loop_idx, [5, 2]) equals `WASM_STATUS_OK`
   - Expected: inst_ok.results[0] equals `10`
   - Expected: inst_ok.steps equals `26`
   - Expected: wasm_instance_initialize(inst_trap) equals ``
   - Expected: wasm_invoke(inst_trap, loop_idx, [5, 2]) equals `WASM_STATUS_TRAP`
   - Expected: inst_trap.trap equals `step budget exceeded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invoke loop_sum with exact and tight max_steps budgets")
val m = wasm_decode_module(wasm_hex_to_bytes(Q5B_M1_SUPERINST_HEX))
var inst_ok = wasm_instance_new(m)
expect(wasm_instance_initialize(inst_ok)).to_equal("")
val loop_idx = m.export_index("loop_sum", 0)
inst_ok.max_steps = 26
expect(wasm_invoke(inst_ok, loop_idx, [5, 2])).to_equal(WASM_STATUS_OK)
expect(inst_ok.results[0]).to_equal(10)
expect(inst_ok.steps).to_equal(26)

var inst_trap = wasm_instance_new(m)
expect(wasm_instance_initialize(inst_trap)).to_equal("")
inst_trap.max_steps = 11
expect(wasm_invoke(inst_trap, loop_idx, [5, 2])).to_equal(WASM_STATUS_TRAP)
expect(inst_trap.trap).to_equal("step budget exceeded")
```

</details>


</details>

### PERF-Q5B-WEB-SEED: Rust Seed MIR Inline and Writeback Fast Path

#### moves MirFunction pool by value in inline_outlined_lambda_calls without cloning

- Inspect mir_inline.rs for ownership-based pool construction


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect mir_inline.rs for ownership-based pool construction")
val src = file_read("src/compiler_rust/compiler/src/codegen/mir_inline.rs")
expect(src.contains("functions.iter().cloned().map(Some).collect()")).to_be(false)
expect(src.contains("functions.into_iter().map(Some).collect()")).to_be(true)
expect(src.contains("pool[callee_idx].as_ref().cloned()")).to_be(false)
```

</details>

#### short-circuits scalar calls via func_has_writeback_candidates while preserving mut and container writeback

- Inspect function_exec.rs for func_has_writeback_candidates gate
- Verify scalar hot loop, mut param writeback, and struct shared container writeback
   - Expected: total equals `124750`
   - Expected: res equals `15`
   - Expected: x equals `15`
   - Expected: xs.len() equals `2`
   - Expected: xs[1] equals `20`
   - Expected: box.items.len() equals `3`
   - Expected: box.items[2] equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect function_exec.rs for func_has_writeback_candidates gate")
val src = file_read("src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs")
expect(src.contains("fn func_has_writeback_candidates(")).to_be(true)

step("Verify scalar hot loop, mut param writeback, and struct shared container writeback")
var total = 0
var i = 0
while i < 500:
    total = q5b_scalar_sum(total, i)
    i = i + 1
expect(total).to_equal(124750)

var x = 5
val res = q5b_mut_bump(x)
expect(res).to_equal(15)
expect(x).to_equal(15)

var xs = [1]
q5b_mut_arr(xs)
expect(xs.len()).to_equal(2)
expect(xs[1]).to_equal(20)

var box = Q5bCounterBox(items: [1, 2], count: 0)
q5b_push_box(box, 3)
expect(box.items.len()).to_equal(3)
expect(box.items[2]).to_equal(3)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
