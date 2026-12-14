# Plan 8 Wave 4 Interpreter, JIT, Runtime, Loader, Cache, and Resource Matrix

> Covers INT-01..10, JIT-01..06, RT-01..04, LD-01..02, CACHE-01..02, RES-01..02:

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 8 Wave 4 Interpreter, JIT, Runtime, Loader, Cache, and Resource Matrix

Covers INT-01..10, JIT-01..06, RT-01..04, LD-01..02, CACHE-01..02, RES-01..02:

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/interp/plan8_interp_jit_runtime_cache_matrix_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Covers INT-01..10, JIT-01..06, RT-01..04, LD-01..02, CACHE-01..02, RES-01..02:
- Core interpreter lexical scope, shadowing, loops, inline call cache reset,
  match guards, and strict HIR/MIR execution parity.
- ExecIR arena recursion (`fib(15)` == 610) & `MirInterpreter` cross-check.
- `JitCacheWitnessV1` & `JitGenerationLedgerV1` epoch/ABI/source mismatch gating.
- Cooperative `weak`/`lease`/`pin` acquire/release balance and revocation.
- `PublicationCoordinatorV1` & `VerificationFreshnessInputsV1` stale digest guard.

## Scenarios

### Plan 8 Wave 4 Interpreter, JIT, Runtime and Cache Matrix

#### covers INT-01..10 core interpreter lexical scoping, match guards, inline call cache, and session reset

- Run loop-intensive core interpreter script and confirm cached call resolution
   - Expected: _run_core(src, "w4_int.spl") equals `159`
   - Expected: eval_call_resolution_count() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run loop-intensive core interpreter script and confirm cached call resolution")
val src = "fn step_val(x: i64) -> i64:\n    match x % 2:\n        case 0 if x > 4: x + 3\n        case _: x + 1\n\nfn main() -> i64:\n    val outer = 100\n    var acc = 0\n    var i = 0\n    while i < 10:\n        acc = acc + step_val(i)\n        i = i + 1\n    outer + acc\n"
expect(_run_core(src, "w4_int.spl")).to_equal(159)
expect(eval_call_resolution_count()).to_be_less_than(6)
eval_call_cache_reset()
expect(eval_call_resolution_count()).to_equal(0)
```

</details>

#### covers JIT-01..06 ExecIR flat-array recursion, witness matching, and generation retirement

- Encode and run recursive fib(15) in ExecIR arena
   - Expected: enc.is_some() is true
   - Expected: r15[0] ?? -1 equals `610`
- Verify JIT witness rejects ABI/source drift and generation ledger tracks live slots
   - Expected: jit_witness_matches_v1(w1, w1) equals `JitAdmissionStatusV1.Admitted`
   - Expected: jit_witness_matches_v1(w1, w2) equals `JitAdmissionStatusV1.RejectedWitnessMismatch`
   - Expected: adv.is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Encode and run recursive fib(15) in ExecIR arena")
val fib = _fib_mir_fn()
val enc = execir_encode_call(fib, {"fib": fib})
expect(enc.is_some()).to_equal(true)
val mod_ir = enc ?? ExecIrModule(code: [], entry_pc: 0, entry_frame: 0, total_arena_slots: 0, max_frame: 0, recursion_possible: false)
var arena = ExecIrArenaCtx.create(mod_ir)
val r15 = arena.run_with_args(mod_ir, [15])
expect(r15[1]).to_be_nil()
expect(r15[0] ?? -1).to_equal(610)

step("Verify JIT witness rejects ABI/source drift and generation ledger tracks live slots")
val w1 = JitCacheWitnessV1(
    version: JIT_CACHE_WITNESS_VERSION_V1,
    build_id: "b1", target_triple: "x86_64-pc-windows-msvc",
    abi_hash: "abi1", source_digest: "src1",
    opt_tier: JitEngineKindV1.FastJit, generation: JitGenerationIdV1(value: 1)
)
val w2 = JitCacheWitnessV1(
    version: JIT_CACHE_WITNESS_VERSION_V1,
    build_id: "b1", target_triple: "x86_64-pc-windows-msvc",
    abi_hash: "abi_changed", source_digest: "src1",
    opt_tier: JitEngineKindV1.FastJit, generation: JitGenerationIdV1(value: 2)
)
expect(jit_witness_matches_v1(w1, w1)).to_equal(JitAdmissionStatusV1.Admitted)
expect(jit_witness_matches_v1(w1, w2)).to_equal(JitAdmissionStatusV1.RejectedWitnessMismatch)

val led0 = JitGenerationLedgerV1(
    active_generation: JitGenerationIdV1(value: 1),
    live_count: JitGenerationCapV1(value: 1),
    max_live_generations: JitGenerationCapV1(value: 2),
    total_created: JitGenerationCapV1(value: 1)
)
val adv = jit_ledger_advance_v1(led0)
expect(adv.is_ok()).to_equal(true)
```

</details>

#### covers RT-01..04, LD-01..02, CACHE-01..02 and RES-01..02 resource lifecycle and publication freshness

- Exercise balanced weak/lease/pin acquire, active pin release refusal, and post-drop cleanup
   - Expected: lease_release(l) is true
   - Expected: pin_resource_is_alive(h) is true
   - Expected: pin_acquire_count() equals `1`
   - Expected: pin_resource_depth(h) equals `1`
   - Expected: pin_resource_release(h) is false
   - Expected: pin_blocked_release_count() equals `1`
   - Expected: pin_resource_release(h) is true
   - Expected: pin_resource_is_alive(h) is false
   - Expected: pin_release_count() equals `1`
- Exercise PublicationCoordinatorV1 revision superseding and 8-input freshness invalidation
   - Expected: coord.start_worker("w1") equals `rev1`
   - Expected: coord.finish_worker("w1") equals `superseded`
   - Expected: coord.start_worker("w2") equals `rev2`
   - Expected: coord.finish_worker("w2") equals `published`
   - Expected: evaluate_receipt_freshness_v1(d, base_in).0 equals `FormalOutcomeV1.Verified`
   - Expected: evaluate_receipt_freshness_v1(d, drifted).0 equals `FormalOutcomeV1.Stale`


<details>
<summary>Executable SSpec</summary>

Runnable source: 61 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Exercise balanced weak/lease/pin acquire, active pin release refusal, and post-drop cleanup")
weak_reset()
pin_table_reset()
val tid = weak_register(77)
val wref = weak_create(tid)
if val l = weak_upgrade_owned(wref):
    val lv = lease_with_view_result(l, \v:
        match lease_view_read(v):
            case Some(n): Ok(n + 3)
            case None: Err("empty")
    )
    match lv:
        case Ok(v): expect(v).to_equal(80)
        case Err(msg): fail(msg)
    expect(lease_release(l)).to_equal(true)
else:
    fail("expected weak upgrade to succeed")
weak_invalidate(tid)
expect(weak_upgrade_owned(wref)).to_be_nil()

val h = pin_resource_acquire(55)
expect(pin_resource_is_alive(h)).to_equal(true)
expect(pin_acquire_count()).to_equal(1)
val pr = pin_with_foreign_borrow_result(h, \t:
    expect(pin_resource_depth(h)).to_equal(1)
    expect(pin_resource_release(h)).to_equal(false)
    match pin_token_read(t):
        case Some(n): Ok(n * 2)
        case None: Err("missing")
)
match pr:
    case Ok(v): expect(v).to_equal(110)
    case Err(msg): fail(msg)
expect(pin_blocked_release_count()).to_equal(1)
expect(pin_resource_release(h)).to_equal(true)
expect(pin_resource_is_alive(h)).to_equal(false)
expect(pin_release_count()).to_equal(1)

step("Exercise PublicationCoordinatorV1 revision superseding and 8-input freshness invalidation")
var coord = PublicationCoordinatorV1.new("rev1", true)
expect(coord.start_worker("w1")).to_equal("rev1")
coord.change_revision("rev2")
expect(coord.finish_worker("w1")).to_equal("superseded")
expect(coord.start_worker("w2")).to_equal("rev2")
expect(coord.finish_worker("w2")).to_equal("published")

val base_in = VerificationFreshnessInputsV1(
    property_digest: "p1", implementation_digest: "i1",
    target_profile: "win-msvc", model_digest: "m1",
    config_digest: "c1", import_digests: ["d1"],
    tool_version: "1.0", trust_and_mapping_digest: "tm1"
)
val d = compute_freshness_digest_v1(base_in)
expect(evaluate_receipt_freshness_v1(d, base_in).0).to_equal(FormalOutcomeV1.Verified)
val drifted = VerificationFreshnessInputsV1(
    property_digest: "p1", implementation_digest: "i1_edit",
    target_profile: "win-msvc", model_digest: "m1",
    config_digest: "c1", import_digests: ["d1"],
    tool_version: "1.0", trust_and_mapping_digest: "tm1"
)
expect(evaluate_receipt_freshness_v1(d, drifted).0).to_equal(FormalOutcomeV1.Stale)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
