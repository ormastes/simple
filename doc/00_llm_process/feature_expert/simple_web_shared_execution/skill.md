# Simple Web Shared Execution Feature Expert

## Role

Own the process knowledge that every web-engine, web-script (JS / SimpleScript
/ WASM), interpreter, JIT, hotspot and web-text lane shares. Read this before
starting or reviewing work in any of those lanes.

## Read first

- Design (owner document, source of truth):
  [`doc/05_design/ui/web/simple_web_shared_execution.md`](../../../05_design/ui/web/simple_web_shared_execution.md).
  Part 1 (sections 1 to 6.5) is landed; sections 7 to 22 are pending. Its
  Appendix R is the reconciliation against the lanes below: status tables
  (R.2, R.3), conflict resolutions (R.4), the lane map (R.6) and open owner
  decisions (R.7).
- Requirements:
  [`doc/02_requirements/ui/web/simple_web_shared_execution.md`](../../../02_requirements/ui/web/simple_web_shared_execution.md).
- Lane documents that this one supersedes where they disagree (each is in an
  open PR, not on the release branch, as of 2026-12-01): page-script design
  `doc/05_design/ui/web/simple_page_script_shared_execution.md` (#13335), JS
  roadmap `doc/05_design/lib/js_engine/js_engine_execution_perf_roadmap.md`
  (#13313, #13346, #13347), WASM roadmap
  `doc/05_design/lib/web/wasm_engine_performance_roadmap.md` (#13319).
- Async: [`doc/03_plan/language/concurrency/gc_nogc_async_api_unification.md`](../../../03_plan/language/concurrency/gc_nogc_async_api_unification.md).

## Decisions D01 to D14 (short form; the design's 1.1 table is authoritative)

- D01 share execution infrastructure across Simple, SS, JS, WASM.
- D02 keep JS and WASM semantics explicit; never translate them through ad hoc Simple source.
- D03 interpreter, AOT and JIT change code production, not authority or behaviour.
- D04 SS is ordinary Simple through a restricted web entry; retire the separate evaluator after parity and isolation gates.
- D05 UTF-8 is the internal text default; JS / DOM code-unit strings live in a distinct lossless compatibility type.
- D06 convert text only at specified boundaries; never transcode binary bodies or WASM modules.
- D07 extend the existing DOM storage; one authoritative DOM owner.
- D08 one typed host interface; bindings generated per language; stable handles.
- D09 trusted GUI callbacks are direct typed calls; page scripts reach only exported endpoints.
- D10 authority belongs to the execution context; compilation never expands it.
- D11 lifetimes explicit; navigation, cancellation, traps and failed construction release ownership.
- D12 loader and pure-Simple linker reuse the same mechanisms with separate policy.
- D13 the default frontend stays small; web providers are selectable and lazily initialized.
- D14 executable evidence only: a plan, enum, example recognizer or emitted object file proves nothing.

## Owner decisions so far

- Seed changes and a seed redeploy are approved.
- Page Simple is exactly Simple; JS spellings (`null`, `undefined`, `===`, `&&`, `!`, JS truthiness, mixed-type `==`) are dropped, no compatibility mode.
- No compiled page tier before the seed sandbox (TODO 581-583 deployed), trusted bundles included.
- Hosted first; baremetal keeps the interpreter fallback (TODO 585).
- The 0.9 s runaway bound of the transitional SS VM is accepted for now.
- Async plan: its D1 to D6 decided, including renames R1 to R6 (written async-D1, async-R1 in the design to avoid confusion with D01 to D14). Step 6 browser pump approved; whether that lifts the step 2 gate for step 6 is open (design R.7 item 5).
- Script-originated event dispatch is an interpreter-side walk over the single host listener table.
- Text slice units: `substring` / `slice(a, b)` / `index_of` / `find` take BYTE offsets; `len()`, `s[i]`, `s[a:b]` are code points (2026-11-13).

## TODO id ranges per lane

| Lane | Ids |
|---|---|
| JS perf | 527-530, 571-572 |
| SS on web (incl. seed JIT sandbox rows) | 581-589 |
| WASM | 590-594 |
| JS libraries | 600-607 |
| JS async | 610-614 |
| Web hot path | 620 and up |
| UTF-8 and text | 640 and up |
| Hotspot / shared IR service | 660 and up |
| Evidence integrity (shortcut removal, benchmark oracle) | not reserved; 680 and up proposed |

`todo_db.sdn` on `release/1.0.0` ended at 526 on 2026-12-01 and several open
PRs numbered from 527 independently: renumber into the range before landing.

## Traps

- A result that an exact-source shortcut can produce is not evidence.
  `src/lib/nogc_sync_mut/js/engine/runtime.spl` `_eval_browser_host_fast_path`
  compares the whole script text against literals (109 lines on 2026-12-01)
  before the interpreter runs. Test with runtime-computed inputs and more than
  one spelling.
- Record the producer binary and the execution path with every timing. A run
  through the seed interpreter is not a measurement of the production
  composition.
- `rt_jit_compile_source` is not sandboxed until TODO 581-583 (owner gate; 588
  and 589 proposed as additions, design R.7 item 8) are
  in the deployed seed. No page path may call it before then.
- JS and WASM do not emit Simple source to reach native code; they wait for the
  IR entry (TODO 584, design R.4 a).
- "Tier 2" and a selected backend are policy values today, not a running
  optimizing compiler (`_promote_slot` in `tiered_jit_manager.spl`).

## Shared execution contracts (lane L10, TODO 660-666)

- `src/lib/common/exec_contract/` holds the pure contracts: `abi.spl`
  (`AbiValueKind`, `AbiDescriptor`), `host_operation.spl`, `function_unit.spl`
  (`FunctionUnit`, `function_unit_admission`, `function_unit_eligibility`,
  `CompileBudget`), `profile_key.spl` (`ProfileKey`, `ProfileTable`). It imports
  no compiler and no browser module; keep it that way and at 10 files or fewer.
- Checks return `""` or a stable reason text (`unit-ir-not-validated`,
  `unit-import-unbound`, `host-authority-missing`, ...). Specs compare those
  texts, so treat them as contract.
- Eligibility is computed and capped at baseline: naming
  `RecoveryCapability.FrameState` does not raise it while no optimizing compiler
  runs.
- `AbiValueKind` codes 1..5 are also the JIR v1 type codes; do not renumber.
- Spec: `test/01_unit/lib/common/exec_contract/exec_contract_spec.spl`.
- Not there yet (TODO 660): benefit estimate, `CodeVersion` states, failure
  suppression, the `host_abi_id` digest.

## Browser Production Section 4 Perf Guardrails (2026-12-08)

- Cross-reference: `doc/03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md` and `src/app/browser/qual_policy_v1.spl` (`evaluate_perf_joint_gate_v1`).
- Any benchmark claiming JS/SimpleScript/WASM/DOM parity under Section 4 must:
  1. Remove or bypass `_eval_browser_host_fast_path` literal shortcuts (`D14`);
  2. Enforce `TODO 581-583` sandboxed JIT readiness before running compiled page tiers (`D10`);
  3. Route `ObjectStore` shape-guarded constructor/getter JIR lowering through the shared IR entry (`D02`, `TODO 584`);
  4. Run `>= 30` alternating paired blocks under `perf_joint_compare_v1` (upward-rounded fixed-point ratios; `ratio_p95 + ratio_rss < 2.0` required whenever either regresses), keeping seed timings strictly separated as `DIAGNOSTIC_SEED_ONLY`.
  5. Enforce sparse DOM indexing (`whole_index_rebuilds == 0` via `DomSparseEditCounterV1` in `src/app/browser_qual/perf_paired_runner_v1.spl`) alongside canonical `simple.browser-qual-run-receipt/v1` SDN receipts.

