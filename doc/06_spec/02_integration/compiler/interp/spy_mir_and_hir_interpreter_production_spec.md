# spy_mir_and_hir_interpreter_production_spec

> Validates production Spy checked-interpreter execution across BOTH the MIR interpreter

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# spy_mir_and_hir_interpreter_production_spec

Validates production Spy checked-interpreter execution across BOTH the MIR interpreter

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/interp/spy_mir_and_hir_interpreter_production_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates production Spy checked-interpreter execution across BOTH the MIR interpreter
(`MirInterpreter`) and HIR production interpreter (`InterpreterBackendImpl`): integer UB
detection, bounds faults, non-suppressible language bounds under `@no_sanitize`, pool reuse,
fail-closed attribute validation, ExecIR vs CheckedTreeWalk routing, and Todo-1206 entrypoints.

Scope: app.compile.spy_mir_interp_runner_v1, compiler.interp, compiler.backend.spy_hir_interp_hook_v1
Requirements: REQ-SAN-002, REQ-SAN-006, REQ-SAN-009, REQ-SAN-017, REQ-SAN-023, REQ-SAN-028, REQ-SPY-004, REQ-JNT-001
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_interpreter_completion_carbon_plan_2026-12-15.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network, or external debug daemon is required.
## Operator workflow
Run `bin/simple test test/02_integration/compiler/interp/spy_mir_and_hir_interpreter_production_spec.spl`; every scenario passes.
## Evidence
Each scenario records finding counts, engine routes, suppression hits, and wire categories from real source compilation and execution.
## Limitations
Interpreter-mode integration suite. Native host-only ELF emission is validated by `test/fixtures/spy/native_qual_probe`.
## Verification guidance and troubleshooting
Inspect `compile_error`, `runtime_error`, and decoded finding records on failure; fix the owning engine or attribute pass and re-run.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### detects signed overflow, shift UB, and div-zero symmetrically across MIR and HIR while preserving fast siblings

_Section: Primary workflow_

- Run a multi-function program with overflow/div-zero in checked MIR and HIR engines
   - Expected: mir_div.compile_error equals ``
   - Expected: hir_div.compile_error equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-006
# @req REQ-SAN-028
# @req REQ-SPY-004
step("Run a multi-function program with overflow/div-zero in checked MIR and HIR engines")
val arith_src = "fn sibling_add(x: i64) -> i64:\n    x + 1\n\nfn bad_div() -> i64:\n    val s = sibling_add(41)\n    s / 0\n"
val mir_div = run_source_in_checked_interpreter_v1(_make_cfg(arith_src, "mir", "bad_div", ["bad_div"], ["undefined"], false))
val hir_div = run_source_in_checked_interpreter_v1(_make_cfg(arith_src, "hir", "bad_div", ["bad_div"], ["undefined"], false))
val shift_src = "fn bad_shift(sh: i64) -> i64:\n    1 << sh\n"
val mir_sh = run_source_in_checked_interpreter_v1(_make_cfg(shift_src, "mir", "bad_shift", ["bad_shift"], ["undefined"], false, [64]))
val hir_sh = run_source_in_checked_interpreter_v1(_make_cfg(shift_src, "hir", "bad_shift", ["bad_shift"], ["undefined"], false, [64]))
val ovf_src = "fn bad_add(delta: i64) -> i64:\n    9223372036854775807 + delta\n"
val mir_ovf = run_source_in_checked_interpreter_v1(_make_cfg(ovf_src, "mir", "bad_add", ["bad_add"], ["undefined"], false, [1]))
val hir_ovf = run_source_in_checked_interpreter_v1(_make_cfg(ovf_src, "hir", "bad_add", ["bad_add"], ["undefined"], false, [1]))
val capture = "mir_div={mir_div.finding_count}|hir_div={hir_div.finding_count}|mir_execir={mir_div.execir_fn_runs}|mir_sh={mir_sh.finding_count}|hir_sh={hir_sh.finding_count}|mir_ovf={mir_ovf.finding_count}|hir_ovf={hir_ovf.finding_count}"
expect(mir_div.compile_error).to_equal("")
expect(hir_div.compile_error).to_equal("")
expect(mir_div.finding_count).to_be_greater_than(0) # explained: div-zero finding emitted
expect(hir_div.finding_count).to_be_greater_than(0) # explained: div-zero finding emitted
expect(mir_div.checked_fn_runs).to_be_greater_than(0) # explained: selected function took CheckedTreeWalk
expect(mir_div.execir_fn_runs).to_be_greater_than(0) # explained: unselected callee sibling_add took ExecIR
expect(mir_sh.finding_count).to_be_greater_than(0) # explained: shift width 64 finding emitted
expect(hir_sh.finding_count).to_be_greater_than(0) # explained: shift width 64 finding emitted
expect(mir_ovf.finding_count).to_be_greater_than(0) # explained: signed i64 overflow finding emitted
expect(hir_ovf.finding_count).to_be_greater_than(0) # explained: signed i64 overflow finding emitted
expect(_first_rec(mir_div)).to_contain("ARITH-DIV-01")
expect(_first_rec(hir_div)).to_contain("ARITH-DIV-01")
expect(capture).to_contain("mir_div=1|hir_div=1")
```

</details>

#### catches pre-effect stale pool reads across MIR and HIR without exposing payload

- Run __spy_pool_acquire_v1 -> release -> re-acquire -> stale read under both MIR and HIR
   - Expected: mir_p.finding_count equals `expected_stale_count`
   - Expected: hir_p.finding_count equals `expected_stale_count`
   - Expected: _first_rec(mir_p).ends_with("\tfalse") is true
   - Expected: _first_rec(hir_p).ends_with("\tfalse") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-002
# @req REQ-JNT-001
step("Run __spy_pool_acquire_v1 -> release -> re-acquire -> stale read under both MIR and HIR")
val pool_src = "extern fn __spy_pool_acquire_v1(slot_id: i64, payload: i64, extent: i64) -> i64\n" +
    "extern fn __spy_pool_release_v1(slot_id: i64, generation: i64) -> i64\n" +
    "extern fn __spy_pool_read_v1(slot_id: i64, generation: i64, offset: i64, width: i64) -> i64\n\n" +
    "fn stale_read() -> i64:\n" +
    "    val g1 = __spy_pool_acquire_v1(7, 17, 8)\n" +
    "    val _rel = __spy_pool_release_v1(7, g1)\n" +
    "    val g2 = __spy_pool_acquire_v1(7, 41, 8)\n" +
    "    val leaked = __spy_pool_read_v1(7, g1, 0, 8)\n" +
    "    leaked + g2\n"
val mir_p = run_source_in_checked_interpreter_v1(_make_cfg(pool_src, "mir", "stale_read", ["stale_read"], ["address"], false))
val hir_p = run_source_in_checked_interpreter_v1(_make_cfg(pool_src, "hir", "stale_read", ["stale_read"], ["address"], false))
val capture_pool = "mir={mir_p.finding_count}|hir={hir_p.finding_count}"
val expected_stale_count: i64 = 1 # explained: single stale pool handle read stops before payload read
expect(mir_p.finding_count).to_equal(expected_stale_count)
expect(hir_p.finding_count).to_equal(expected_stale_count)
expect(_first_rec(mir_p)).to_contain("POOL-STALE-HANDLE-01")
expect(_first_rec(hir_p)).to_contain("POOL-STALE-HANDLE-01")
expect(_first_rec(mir_p).ends_with("\tfalse")).to_equal(true)
expect(_first_rec(hir_p).ends_with("\tfalse")).to_equal(true)
expect(capture_pool).to_contain("mir=1|hir=1")
```

</details>

#### honors @no_sanitize(undefined) suppression while keeping required bounds checks non-suppressible (S23)

- Run @no_sanitize(undefined, reason: ...) overflow wrap vs @no_sanitize(address, reason: ...) array OOB
   - Expected: mir_sup.finding_count equals `zero_suppressed`
   - Expected: hir_sup.finding_count equals `zero_suppressed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-017
# @req REQ-SAN-023
step("Run @no_sanitize(undefined, reason: ...) overflow wrap vs @no_sanitize(address, reason: ...) array OOB")
val sup_src = "@no_sanitize(undefined, reason: \"intentional wrap\")\nfn wrap_ok(delta: i64) -> i64:\n    9223372036854775807 + delta\n"
val mir_sup = run_source_in_checked_interpreter_v1(_make_cfg(sup_src, "mir", "wrap_ok", ["wrap_ok"], ["undefined"], false, [1]))
val hir_sup = run_source_in_checked_interpreter_v1(_make_cfg(sup_src, "hir", "wrap_ok", ["wrap_ok"], ["undefined"], false, [1]))
val oob_src = "@no_sanitize(address, reason: \"attempt bypass bounds\")\nfn bad_idx() -> i64:\n    val xs = [10, 20, 30]\n    xs[9]\n"
val mir_oob = run_source_in_checked_interpreter_v1(_make_cfg(oob_src, "mir", "bad_idx", ["bad_idx"], ["address"], false))
val hir_oob = run_source_in_checked_interpreter_v1(_make_cfg(oob_src, "hir", "bad_idx", ["bad_idx"], ["address"], false))
val capture_s23 = "sup_hits={mir_sup.suppressed_hits}/{hir_sup.suppressed_hits}|oob={mir_oob.finding_count}/{hir_oob.finding_count}"
val zero_suppressed: i64 = 0 # explained: @no_sanitize(undefined) suppresses overflow finding
expect(mir_sup.finding_count).to_equal(zero_suppressed)
expect(hir_sup.finding_count).to_equal(zero_suppressed)
expect(mir_sup.suppressed_hits).to_be_greater_than(zero_suppressed)
expect(hir_sup.suppressed_hits).to_be_greater_than(zero_suppressed)
expect(mir_oob.finding_count).to_be_greater_than(zero_suppressed)
expect(hir_oob.finding_count).to_be_greater_than(zero_suppressed)
expect(_first_rec(mir_oob)).to_contain("ADDR-BOUNDS-01")
expect(_first_rec(hir_oob)).to_contain("ADDR-BOUNDS-01")
expect(capture_s23).to_contain("sup_hits=1/1")
```

</details>

#### rejects malformed @sanitize/@no_sanitize attributes fail-closed and discovers @sanitize targets

- Compile invalid @no_sanitize without reason and auto-discover @sanitize(undefined)
   - Expected: res_disc.discovered_functions.len() equals `one_discovered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-017
step("Compile invalid @no_sanitize without reason and auto-discover @sanitize(undefined)")
val bad_nosan = "@no_sanitize(address)\nfn f() -> i64:\n    1\n"
val bad_empty = "@sanitize()\nfn g() -> i64:\n    1\n"
val disc_src = "@sanitize(undefined)\nfn hot_div() -> i64:\n    10 / 0\n"
val res_bad1 = run_source_in_checked_interpreter_v1(_make_cfg(bad_nosan, "mir", "f", [], [], true))
val res_bad2 = run_source_in_checked_interpreter_v1(_make_cfg(bad_empty, "mir", "g", [], [], true))
val res_disc = run_source_in_checked_interpreter_v1(_make_cfg(disc_src, "mir", "hot_div", [], [], true))
val one_discovered: i64 = 1 # explained: exactly hot_div carries @sanitize(undefined)
val zero_count: i64 = 0 # explained: non-zero findings required from @sanitize target
expect(res_bad1.compile_error).to_contain("E_NOSAN_REASON_REQUIRED")
expect(res_bad2.compile_error).to_contain("E_SANITIZE_EMPTY")
expect(res_disc.discovered_functions.len()).to_equal(one_discovered)
expect(res_disc.discovered_families).to_contain("undefined")
expect(res_disc.finding_count).to_be_greater_than(zero_count)
```

</details>

#### wires all Todo-1206 modules into active owners (decorators, broker adapter, loader, lsan)

- Exercise decorator recognition, debug broker Spy enable/disable, hot-swap export, and LSan reachability
   - Expected: known_ok is true
   - Expected: en_res.is_ok() is true
   - Expected: SMF_E_HOTSWAP_FULL_V1 equals `SMF-E-HOTSWAP-FULL`
   - Expected: LOADER_HOTSWAP_MAX_SLOTS_V1 equals `expected_max_slots`
   - Expected: scan_out.scan_complete is true
   - Expected: scan_out.unreachable_ids.len() equals `zero_leaks`
   - Expected: dis_st == SpyExecutionStatusV1.Completed is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-009
# @req REQ-SPY-004
step("Exercise decorator recognition, debug broker Spy enable/disable, hot-swap export, and LSan reachability")
val known_ok = parser_is_known_decorator("sanitize") and parser_is_known_decorator("no_sanitize") and parser_is_known_decorator("sklee")
val tmp_root = "/tmp/spy-broker-int-{time_now_unix_micros()}"
val backend = debug_service_backend_at_v1(tmp_root)
val qid = QualifiedSessionId(daemon: DaemonName(value: "lldb"), sid: "d1", incarnation: 0)
val prof_sdn = "sanitizer:\n  schema_version: 1\n  mode: launch\n  provider: mir_interpreter\n  families: [\"address\"]\n"
val en_res = debug_service_spy_enable_v1(backend, qid, prof_sdn, "req-b1", 1)
val dis_st = debug_service_spy_disable_v1(backend, qid, false)
lsan_reset()
lsan_enable()
val scan_out = lsan_scan_roots_v1([1, 2], [1], [LsanNodeEdgeV1(from_id: 1, to_id: 2, is_interior: false)], false, 16, false)
lsan_disable()
lsan_reset()
val expected_max_slots: i64 = 8 # explained: LOADER_HOTSWAP_MAX_SLOTS_V1 fixed 8-slot pin table
val zero_leaks: i64 = 0 # explained: node 2 is reachable from root 1
expect(known_ok).to_equal(true)
expect(en_res.is_ok()).to_equal(true)
expect(SMF_E_HOTSWAP_FULL_V1).to_equal("SMF-E-HOTSWAP-FULL")
expect(LOADER_HOTSWAP_MAX_SLOTS_V1).to_equal(expected_max_slots)
expect(scan_out.scan_complete).to_equal(true)
expect(scan_out.unreachable_ids.len()).to_equal(zero_leaks)
expect(dis_st == SpyExecutionStatusV1.Completed).to_equal(true)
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

## Provenance

Source: `test/02_integration/compiler/interp/spy_mir_and_hir_interpreter_production_spec.spl`; SHA-256: `407db0581482ee7df28016a7ac18fee9721c306db0bf01d273af8632b5edea79`.
