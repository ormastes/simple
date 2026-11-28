# Web Script Engines Native AgentScript & Performance Specification

**Spec:** [web_script_engines_perf_spec.spl](file:///Users/ormastes/work/carbon_chrome_layout/test/05_perf/web/web_script_engines_perf_spec.spl)  
**Requirements:** `REQ-WEB-PERF-001`, `REQ-WEB-AGENT-SCRIPT-001`  

## Scenarios Covered

### Scenario 1: Native `<script type="text/agent">` and `application/agent-script` in `BrowserSession`
- **Setup:** Open a multi-engine document mixing `<script>`, `<script type="text/simple">`, `<script type="text/agent">`, and `<script type="application/agent-script">`, followed by `session.eval_agent_script(...)`.
- **Expected:**
  - All four script blocks execute in document order against the shared `BeDomNode` tree.
  - `session.agent_receipts` records structured SDN receipts (`ok: true`) without fallback to the JS engine.
  - AgentScript `log` lines propagate to `session.console_logs()`.
  - `eval_agent_script` mutates live DOM nodes incrementally and updates `session.current_dom`.

### Scenario 2: Semantics-Preserving Warm Script & Pointer Drag Performance
- **Optimizations Covered:**
  - **JS Engine:** byte-indexed `js_source_delimiters_balanced` & `_js_parser_expression` with single-pass top-level operator bitmask, 64-entry AST cache in `JsInterpreter`, `has_buffer_views` guard on numeric property lookups, block/loop `Environment` elision when no lexical declarations exist, and O(1) `document.__simple_by_id`.
  - **SimpleScript / AgentScript:** fixed `_ss_replace_node_by_id` non-cloning subtree propagation, O(1) DOM node/id cache on `SimpleScriptDomVm`, byte-indexed single-pass op-mask scanner, and `execute_agent_script_on_dom`.
  - **BrowserSession:** lazy JS VM creation for non-JS pages, single-pass listener-gated event dispatch & GC gating, and incremental `_refresh_dom_node`.
- **Paired Benchmark Evidence (`--mode=interpreter --memory-limit=2G`):**

| Workload | Baseline p50 (us) | After p50 (us) | Speedup | Ratio |
|---|---:|---:|---:|---:|
| `js_eval_workload` | 197,256 | 178,181 | 1.11x | 0.903 |
| `ss_eval_workload` | 301,348 | 104,744 | 2.88x | 0.348 |
| `session_open_multi` | 11,715,391 | 3,983,049 | 2.94x | 0.340 |
| `session_event_drag_js` | 2,713,754 | 1,989,733 | 1.36x | 0.733 |
| `session_event_drag_ss` | 1,458,309 | 171,232 | 8.52x | 0.117 |
| **Total wall time** | **121.77 s** | **45.45 s** | **2.68x** | **0.373** |

- **Memory Ratio (`/usr/bin/time -l`):**
  - Peak memory footprint: `1,425,295,016` -> `1,770,080,320` bytes (`1.242x`), combined `time_ratio + memory_ratio = 1.615 < 2.0`.
  - Maximum resident set size: `1,163,165,696` -> `1,611,464,704` bytes (`1.385x`), combined `time_ratio + memory_ratio = 1.758 < 2.0`.
