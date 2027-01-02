# Wave K Lane 2 — Web DOM & JS Engine Fixes and Closures (2027-01-01)

- **Host:** `linux_x86_64`
- **Base:** `origin/release/1.0.0` (`a666deb4d4`)
- **Admitted Pure-Simple Stage-2 LLVM Binary:**
  - Path: `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wI_all_out/stage2/x86_64-unknown-linux-gnu/simple`
  - `source_sha`: `6082bb045e6572be1eb6aca7aac008ec0be2198d`
  - `sha256`: `8174f449ba826051e0bb3e93dda59d7d8cf8f772115fd817c0d2053f2c7c4bda`
- **Public ABI Impact:** Zero (`simple_gc_async_mut` and `simple_nogc_sync_mut` both `REBUILD_LIB, body-changed-relink-consumers`; no `carbon_lib_packs.sdn` version bump required).

## 1. CLOSED — `js_class_derived_new_twice_step_limit_2026-12-31` (P2, `allowed_common_global`)

- **Root Cause:** In `src/lib/nogc_sync_mut/js/engine/interpreter_string_methods.spl` (`_release_call_frames`), releasing an inner empty-body constructor frame (`super()` on a base class with an empty body) unconditionally set `self.execution_env_seen = after_next` when `after_next <= fn_env`. Because no `eval_expression` had run yet to charge the outer derived constructor frame, `execution_env_seen` jumped past the uncharged outer frame. When the outer empty derived constructor returned, `_release_call_frames` refunded that uncharged frame, inflating `steps_remaining` and decrementing `memory_units_used` below `0`; on the second `new B()`, `charge_memory` overflowed `9223372036854775807 - memory_units_used`, poisoning `stop_reason` and causing the next `eval_expression` to fail with `Script execution step limit reached`. Additionally, `src/lib/js/types/ast_types.spl` lacked the `JsStatement.With` variant present in `src/lib/nogc_sync_mut/js/types/ast_types.spl`, blocking Stage-2 HIR lowering of the JS engine.
- **Fix:** Guarded `self.execution_env_seen = after_next` with `elif after_next < self.execution_env_seen:` in `_release_call_frames`, and synced `With(object: JsExpression, body: [JsStatement])` in `src/lib/js/types/ast_types.spl`.
- **Verification:**
  - Reproducer: `test/01_unit/lib/nogc_sync_mut/js/engine/js_class_derived_new_twice_repro_spec.spl` -> **2/2 PASS, 0 failed**.
  - Prevention: `test/01_unit/lib/nogc_sync_mut/js/engine/js_class_derived_new_twice_prevention_spec.spl` -> **3/3 PASS, 0 failed**.
  - Regressions: `js_step_budget_spec.spl` (**13/13 PASS**), `js_env_release_spec.spl` (**17/17 PASS**).
  - Live Stage-2 LLVM native execution (`$S2 native-build --backend llvm --source src/lib --entry build/tmp_gate/s2_js_probe.spl --entry-closure`, 172 modules / 157 objects linked & executed): **`WK_LANE2_JS_S2_PROBE_DONE checks=13 fails=0`** (`b3_iife`, `b3_top`, `b3_3level`, `b3_budget_steps`, `b3_budget_mem` all PASS, RC=0).

## 2. CLOSED — `js_semicolon_insertion_missed_line_ends_2026-12-31` (P3, `allowed_common_global`)

- **Root Cause:** In `src/lib/nogc_sync_mut/js/engine/parser.spl`:
  - (a) `_js_parser_break_ends_statement` did not recognize a regex literal ending at `/` as statement-ending.
  - (b) Keyword-named properties (`Symbol.for('q')`, `m.default`) were misclassified as `for (...)` loop headers in `_js_parser_split_core_d` and non-ending keywords in `_js_parser_break_ends_statement` because `.` before the word was not checked.
  - (c) Identifier `from` was unconditionally blocked as a continuation keyword even outside `import`/`export` statements.
  - (d) Prefix `++`/`--` at the start of a line (`i\n++\nj`) was misclassified as a postfix operator because `_js_parser_break_ends_statement` did not require a preceding operand token before `++`/`--`.
  - (e) `U+2028` (and `U+2029`) line terminators were not recognized in `_js_parser_blank_comments`, `_js_parser_comment_end`, `_js_parser_regex_end_after`, or `js_source_syntax_error`.
  - (f) A `{` block opening the next line returned `false` unconditionally instead of splitting when `{` does not continue a `class`/`extends`/`function`/`switch`/`catch` header.
- **Fix:** Added private helpers (`_js_is_unicode_line_sep_at`, `_js_find_line_term`, `_js_parser_is_prop_name`, `_js_parser_is_module_stmt`, `_js_parser_is_brace_head_open`, `_js_parser_brace_continues_prev`), tracked `regex_end` and `brace_head_end` in `_js_parser_split_core_d`, fixed postfix `++`/`--` operand detection, and normalized outside-string/template `U+2028`/`U+2029` line terminators in `_js_parser_blank_comments` and `js_source_syntax_error`.
- **Verification:**
  - Reproducer: `test/01_unit/lib/nogc_sync_mut/js/engine/js_semicolon_insertion_line_ends_repro_spec.spl` -> **6/6 PASS, 0 failed**.
  - Prevention: `test/01_unit/lib/nogc_sync_mut/js/engine/js_semicolon_insertion_line_ends_prevention_spec.spl` -> **5/5 PASS, 0 failed**.
  - Regression: `js_semicolon_insertion_with_spec.spl` -> **16/16 PASS, 0 failed**.
  - Stage-2 `check src/lib/nogc_sync_mut/js/engine/parser.spl` -> **`PARSER_S2_CHECK_RC=0`**.
  - Live Stage-2 LLVM native execution:
    - Parser probe (`s2_parser_probe_bin`, 15 modules / 12 objects): **`WK_LANE2_PARSER_S2_PROBE_DONE checks=13 fails=0`** (RC=0).
    - Full JS runtime probe (`s2_js_probe_bin`, 172 modules / 157 objects): **`WK_LANE2_JS_S2_PROBE_DONE checks=13 fails=0`** (`b4_a_regex`, `b4_a_div`, `b4_b_props`, `b4_c_from`, `b4_d_pp`, `b4_d_postfix`, `b4_e_u2028`, `b4_f_block` all PASS, RC=0).

## 3. VERIFICATION_PENDING — `web_page_text_node_value_lost_across_scripts_2026-12-31` (P2)

- **Root Cause:** In `src/lib/gc_async_mut/web/browser_session.spl`, `sync_dom_with_capability` only checked dirty state on bound element/style/attr host objects (`dom_element_ids`, `dom_style_ids`, `dom_attr_ids`). When a script mutated only `nodeValue` (or `data`/`textContent`) on a page text node (`#text`), only that text host object was marked dirty in `object_store.dirty_obj_ids`; `sync_dom_with_capability` skipped its parent element, and `_flush_runtime_side_effects_and_pump_history` cleared dirty objects without propagating the edit to the host DOM or parent element mirrors.
- **Fix:** Inlined dirty text/comment node reconciliation at the start of `sync_dom_with_capability` (using `object_store.dirty_obj_ids` and `__simple_was`, reconciling `data`/`nodeValue`/`textContent`, walking `parentNode` to the nearest bound DOM element, and marking `__simple_children_dirty = true`), and preserved JS text-node identity across text-only updates when element child structure (`_browser_dom_has_same_child_structure`) is unchanged. Zero public ABI change.
- **Verification:**
  - Reproducer: `test/01_unit/lib/gc_async_mut/web/web_page_text_node_value_repro_spec.spl` -> **2/2 PASS, 0 failed**.
  - Prevention: `test/01_unit/lib/gc_async_mut/web/web_page_text_node_value_prevention_spec.spl` -> **3/3 PASS, 0 failed**.
  - Regression: `test/01_unit/lib/nogc_sync_mut/js/engine/async/js_page_dom_after_job_spec.spl` -> **3/3 PASS, 0 failed**.
  - Stage-2 native/run status: `browser_session.spl` parsed cleanly under Stage-2 (`failed=0`), but its 826-module transitive closure (GPU/Vulkan/engine2d/browser_engine) exceeded the 300s native-build cap (`WEB_PROBE_FINAL_RC=124`) and 90s `run` cap (`S2_RUN_WEB_RC=124`). Held honestly at `verification_pending` pending full Stage-2 web native verification.

## 4. VERIFICATION_PENDING — `web_host_reparse_drops_comments_2026-12-31` (P3)

- **Root Cause:** In `src/lib/gc_async_mut/web/browser_session.spl` and `src/lib/gc_async_mut/web/browser_session_runtime.spl`, when a script set `innerHTML` containing HTML comments (e.g. `'p<!--n-->q'`), `_apply_dom_element_with_capability` reparsed the serialized HTML through `html_tree_builder_build` (which drops comment tokens), overwrote the element's `innerHTML` with comment-stripped `be_dom_serialize_children(next)` (`'pq'`), and `__simple_own_nodes` / `__simple_el_insert_adj_html` failed to preserve/reconstruct `nodeType === 8` comment nodes after `__simple_link_tree()`.
- **Fix:** Preserved comment-bearing `innerHTML` on `BeDomNode` via the internal `\u0000simple-comment-inner-html` metadata attribute (ignored by HTML attribute rendering) across `_apply_dom_element_with_capability`, `_bind_dom_node_rec`, `_refresh_dom_node`, `_adopt_js_element_node`, `adopt_host_body_bridge`, `_browser_dom_assign_ids_from_js_child`, `_browser_host_body_mutation_plan`, `_dom_with_replaced_body_children`, and `_rt_dom_serialize_children_with_comments`, cleared it when replaced by plain text/HTML or ancestor mutation, and updated `__simple_own_nodes` and `__simple_el_insert_adj_html` to reconstruct and preserve comment nodes. Zero public ABI change.
- **Verification:**
  - Reproducer: `test/01_unit/lib/gc_async_mut/web/web_host_reparse_comments_repro_spec.spl` -> **2/2 PASS, 0 failed**.
  - Prevention: `test/01_unit/lib/gc_async_mut/web/web_host_reparse_comments_prevention_spec.spl` -> **3/3 PASS, 0 failed**.
  - Stage-2 native/run status: Same 826-module `browser_session.spl` closure exceeded the 300s native-build cap (`WEB_PROBE_FINAL_RC=124`). Held honestly at `verification_pending` pending full Stage-2 web native verification.
