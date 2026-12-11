# sklee_scalar_and_profile_spec

> Validates strict simple.spy/sklee-v1 SDN profile parsing, @sklee selection precedence,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# sklee_scalar_and_profile_spec

Validates strict simple.spy/sklee-v1 SDN profile parsing, @sklee selection precedence,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/trace/sklee_scalar_and_profile_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates strict simple.spy/sklee-v1 SDN profile parsing, @sklee selection precedence,
bucket_boundary bounded symbolic analysis (0x09 -> 11 and <=11 zero-finding), QF_BV SMT2
emission, exhaustive 256-value u8/integer semantics, contract/budget/COW isolation,
hash-consed collision checks, and worker-pinned query cache hygiene.

Scope: std.common.trace.{sklee_profile_strict_v1, sklee_engine_v1}
Requirements: REQ-SKL-001, REQ-SKL-002, REQ-SKL-003, REQ-SKL-005
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/01_unit/lib/trace/sklee_scalar_and_profile_spec.spl`; every scenario is expected to pass.
## Evidence
Each scenario builds a capture string from the values it observed and asserts on that string, so a failure shows the observed values.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### parses simple.spy/sklee-v1 strictly with zero provider loads and enforces @sklee precedence (SK-01, SK-17, SK-18, SK-20)

_Section: Primary workflow_

- Parse valid bucket-small and full-width U64/I64 bounds, reject malformed profiles, and resolve tag precedence
   - Expected: ok_res.is_ok() is true
   - Expected: wide_res.is_ok() is true
   - Expected: load_cnt equals `0) # explained: profile parse performs zero provider or solver loads`
   - Expected: sel_tag.ok is true
   - Expected: sel_tag.profile_name equals `bucket-small`
   - Expected: sel_ovr.ok is true
   - Expected: sel_ovr.profile_name equals `explicit-prof`
   - Expected: sel_conf.ok is false
   - Expected: sel_conf.error_code equals `SKLEE_PROFILE_E_CONFLICTING_POLICY`


<details>
<summary>Executable SSpec</summary>

Runnable source: 61 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SKL-001
step("Parse valid bucket-small and full-width U64/I64 bounds, reject malformed profiles, and resolve tag precedence")
var u8_types: Dict<text, SkleeIntTypeKindV1> = {}
u8_types["x"] = SkleeIntTypeKindV1.SkleeU8
val ok_res = sklee_profile_parse_strict_v1(_bucket_small_sdn(), u8_types)

var wide_types: Dict<text, SkleeIntTypeKindV1> = {}
wide_types["a"] = SkleeIntTypeKindV1.SkleeU64
wide_types["b"] = SkleeIntTypeKindV1.SkleeI64
val wide_sdn =
    "sklee:\n" +
    "  schema: 1\n" +
    "  name: wide-bounds\n" +
    "  entry: fixture.wide\n" +
    "  symbolic:\n" +
    "    a: [\"0\", \"18446744073709551615\"]\n" +
    "    b: [\"-9223372036854775808\", \"9223372036854775807\"]\n" +
    "  properties: [assertion, postcondition]\n" +
    "  max_steps_per_path: 50\n" +
    "  max_live_states: 8\n" +
    "  max_call_frames: 2\n" +
    "  max_query_ms: 500\n" +
    "  max_run_ms: 1000\n" +
    "  replay_required: [mir]\n" +
    "  replay_optional: []\n"
val wide_res = sklee_profile_parse_strict_v1(wide_sdn, wide_types)

val bad_major = sklee_profile_parse_strict_v1(_bucket_small_sdn().replace("schema: 1", "schema: 2"), u8_types)
val bad_neg_zero = sklee_profile_parse_strict_v1(_bucket_small_sdn().replace("\"0\"", "\"-0\""), u8_types)
val bad_rev = sklee_profile_parse_strict_v1(_bucket_small_sdn().replace("[\"0\", \"9\"]", "[\"9\", \"0\"]"), u8_types)
val bad_ovf = sklee_profile_parse_strict_v1(_bucket_small_sdn().replace("\"9\"", "\"256\""), u8_types)
val bad_lim = sklee_profile_parse_strict_v1(_bucket_small_sdn().replace("max_query_ms: 1000", "max_query_ms: 6000"), u8_types)
val bad_rep = sklee_profile_parse_strict_v1(_bucket_small_sdn().replace("replay_optional: [native]", "replay_optional: [mir]"), u8_types)
val bad_unk = sklee_profile_parse_strict_v1(_bucket_small_sdn() + "  extra: 1\n", u8_types)

val sel_tag = sklee_resolve_profile_selection_v1(None, ["bucket-small"])
val sel_ovr = sklee_resolve_profile_selection_v1(Some("explicit-prof"), ["bucket-small"])
val sel_conf = sklee_resolve_profile_selection_v1(None, ["prof-a", "prof-b"])

var load_cnt: i64 = -1
if val p = ok_res.ok():
    load_cnt = p.provider_load_count

val capture_prof = "ext={SKLEE_ANALYSIS_EXT_V1}|loads={load_cnt}|wide={wide_res.is_ok()}|conf={sel_conf.error_code}"
expect(ok_res.is_ok()).to_equal(true)
expect(wide_res.is_ok()).to_equal(true)
expect(load_cnt).to_equal(0) # explained: profile parse performs zero provider or solver loads
expect(_err_text(bad_major)).to_contain(SKLEE_PROFILE_E_SCHEMA_MAJOR)
expect(_err_text(bad_neg_zero)).to_contain(SKLEE_PROFILE_E_BOUNDS_FORMAT)
expect(_err_text(bad_rev)).to_contain(SKLEE_PROFILE_E_BOUNDS_REVERSED)
expect(_err_text(bad_ovf)).to_contain(SKLEE_PROFILE_E_BOUNDS_OVERFLOW)
expect(_err_text(bad_lim)).to_contain(SKLEE_PROFILE_E_LIMIT_ORDER)
expect(_err_text(bad_rep)).to_contain(SKLEE_PROFILE_E_REPLAY_OVERLAP)
expect(_err_text(bad_unk)).to_contain(SKLEE_PROFILE_E_UNKNOWN_FIELD)
expect(sel_tag.ok).to_equal(true)
expect(sel_tag.profile_name).to_equal("bucket-small")
expect(sel_ovr.ok).to_equal(true)
expect(sel_ovr.profile_name).to_equal("explicit-prof")
expect(sel_conf.ok).to_equal(false)
expect(sel_conf.error_code).to_equal(SKLEE_PROFILE_E_CONFLICTING_POLICY)
expect(capture_prof).to_contain("loads=0")
```

</details>

#### solves bucket_boundary 0x09 -> 11, completes ret<=11 cleanly, and matches 256-input/width oracles (SK-02, SK-03, SK-22)

- Analyze bucket_boundary for post.ret_le_10 vs post.ret_le_11 and check QF_BV SMT2 + exhaustive u8 + 8/16/32/64 int ops
   - Expected: out_fail.branch_arms_visited equals `2) # explained: both low and high branch arms explored`
   - Expected: out_fail.pending_states equals `0) # explained: bounded exploration finishes with zero pending states`
   - Expected: out_fail.inputs_checked equals `10) # explained: full u8 domain 0..9 covers 10 discrete inputs`
   - Expected: out_fail.finding_count equals `1) # explained: post.ret_le_10 flags exactly one failing witness`
   - Expected: out_fail.property_id equals `post.ret_le_10`
   - Expected: out_fail.branch_arm equals `high`
   - Expected: out_fail.finding_status == SkleeFindingStatusV1.Candidate is true
   - Expected: out_fail.exploration_status == SkleeExplorationStatusV1.CompleteWithinDomain is true
   - Expected: out_fail.runtime_epoch_opt.is_none() is true
   - Expected: wit_byte equals `9) # explained: unique 1-byte witness 0x09 triggers ret=11 > 10`
   - Expected: wit_ret equals `11) # explained: witness x=9 yields 9 + 2 = 11 violating ret <= 10`
   - Expected: wit_rt_none is true
   - Expected: out_pass.finding_count equals `0) # explained: relaxing bound to ret<=11 exhausts 10 inputs cleanly`
   - Expected: out_pass.inputs_checked equals `10) # explained: full u8 domain 0..9 checked under relaxed bound`
   - Expected: out_pass.witness_opt.is_none() is true
   - Expected: out_pass.finding_status == SkleeFindingStatusV1.NoneObserved is true
   - Expected: u8_ok is true
   - Expected: int_ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 43 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SKL-002
step("Analyze bucket_boundary for post.ret_le_10 vs post.ret_le_11 and check QF_BV SMT2 + exhaustive u8 + 8/16/32/64 int ops")
var u8_types: Dict<text, SkleeIntTypeKindV1> = {}
u8_types["x"] = SkleeIntTypeKindV1.SkleeU8
val prof = sklee_profile_parse_strict_v1(_bucket_small_sdn(), u8_types).unwrap()

val out_fail = sklee_analyze_bucket_boundary_v1(prof, 10, "sha256:build-bucket", "mir:bucket-v1")
val out_pass = sklee_analyze_bucket_boundary_v1(prof, 11, "sha256:build-bucket", "mir:bucket-v1")
val smt2 = sklee_emit_bucket_qf_bv_smt2_v1()
val u8_ok = sklee_verify_u8_exhaustive_256_v1()
val int_ok = sklee_check_int_semantics_v1()

var wit_byte: i64 = -1
var wit_ret: i64 = -1
var wit_rt_none = false
if val w = out_fail.witness_opt:
    if w.input_bytes.len() == 1:
        wit_byte = w.input_bytes[0] as i64
    wit_ret = w.model_return_i64
    wit_rt_none = w.runtime_epoch_opt.is_none()

val capture_bucket = "arms={out_fail.branch_arms_visited}|x={wit_byte}|ret={wit_ret}|pass_cnt={out_pass.finding_count}"
expect(out_fail.branch_arms_visited).to_equal(2) # explained: both low and high branch arms explored
expect(out_fail.pending_states).to_equal(0) # explained: bounded exploration finishes with zero pending states
expect(out_fail.inputs_checked).to_equal(10) # explained: full u8 domain 0..9 covers 10 discrete inputs
expect(out_fail.finding_count).to_equal(1) # explained: post.ret_le_10 flags exactly one failing witness
expect(out_fail.property_id).to_equal("post.ret_le_10")
expect(out_fail.branch_arm).to_equal("high")
expect(out_fail.finding_status == SkleeFindingStatusV1.Candidate).to_equal(true)
expect(out_fail.exploration_status == SkleeExplorationStatusV1.CompleteWithinDomain).to_equal(true)
expect(out_fail.runtime_epoch_opt.is_none()).to_equal(true)
expect(wit_byte).to_equal(9) # explained: unique 1-byte witness 0x09 triggers ret=11 > 10
expect(wit_ret).to_equal(11) # explained: witness x=9 yields 9 + 2 = 11 violating ret <= 10
expect(wit_rt_none).to_equal(true)
expect(out_pass.finding_count).to_equal(0) # explained: relaxing bound to ret<=11 exhausts 10 inputs cleanly
expect(out_pass.inputs_checked).to_equal(10) # explained: full u8 domain 0..9 checked under relaxed bound
expect(out_pass.witness_opt.is_none()).to_equal(true)
expect(out_pass.finding_status == SkleeFindingStatusV1.NoneObserved).to_equal(true)
expect(smt2).to_contain("(set-logic QF_BV)")
expect(smt2).to_contain("(assert (distinct x #x09))")
expect(u8_ok).to_equal(true)
expect(int_ok).to_equal(true)
expect(capture_bucket).to_contain("x=9|ret=11|pass_cnt=0")
```

</details>

#### separates empty domains, admit blocks, budgets, COW isolation, hash collisions, and stale worker pins (SK-04..05, SK-08, SK-11, SK-14, SK-19, SK-21, SK-23)

- Verify contract classification, independent limits + COW siblings, forced hash collisions, and pinned query cache
   - Expected: c_empty.exploration_status == SkleeExplorationStatusV1.EmptyDomain is true
   - Expected: c_admit.exploration_status == SkleeExplorationStatusV1.IncompleteHiddenObligation is true
   - Expected: c_helper.test_helper_rejected is true
   - Expected: c_callee.callee_pre_obligation_flagged is true
   - Expected: b_loop.triggering_limit equals `loop`
   - Expected: b_rec.triggering_limit equals `recursion`
   - Expected: b_mem.triggering_limit equals `memory`
   - Expected: b_live.triggering_limit equals `live_states`
   - Expected: b_both.confirmed_findings equals `1) # explained: confirmed finding preserved alongside timeout`
   - Expected: b_both.frontier_pending equals `2) # explained: timeout preserves 2 unexplored frontier states`
   - Expected: b_both.cow_sibling_isolated is true
   - Expected: b_gen.exploration_status == SkleeExplorationStatusV1.CompleteWithinDomain is true
   - Expected: id_x != id_c is true
   - Expected: id_x_dup equals `id_x`
   - Expected: prefix_depth equals `2) # explained: constraint spines [1,2,3] and [1,2,4] share 2 prefix nodes`
   - Expected: rec_stale is false
   - Expected: rec_bad_sat is false
   - Expected: rec_ok is true
   - Expected: hit_opt.is_some() is true
   - Expected: qcache.stale_replies_ignored equals `1) # explained: mismatched epoch reply is dropped without caching`
   - Expected: qcache.quarantined equals `1) # explained: invalid SAT model reply is quarantined`


<details>
<summary>Executable SSpec</summary>

Runnable source: 56 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SKL-003
# @req REQ-SKL-005
step("Verify contract classification, independent limits + COW siblings, forced hash collisions, and pinned query cache")
val c_empty = sklee_eval_entry_and_contracts_v1(true, false, false, false)
val c_admit = sklee_eval_entry_and_contracts_v1(false, false, true, false)
val c_helper = sklee_eval_entry_and_contracts_v1(false, false, false, true)
val c_callee = sklee_eval_entry_and_contracts_v1(false, true, false, false)

val b_loop = sklee_run_budget_and_cow_suite_v1("loop")
val b_rec = sklee_run_budget_and_cow_suite_v1("recursion")
val b_mem = sklee_run_budget_and_cow_suite_v1("memory")
val b_live = sklee_run_budget_and_cow_suite_v1("live_states")
val b_both = sklee_run_budget_and_cow_suite_v1("finding_and_timeout")
val b_gen = sklee_run_budget_and_cow_suite_v1("generous")

var arena = sklee_expr_arena_new_v1()
val (a1, id_x) = sklee_expr_intern_v1(arena, SkleeExprOpV1.SkOpSym, "x", 0, 8, false, -1, -1, -1, true)
val (a2, id_c) = sklee_expr_intern_v1(a1, SkleeExprOpV1.SkOpConst, "", 9, 8, false, -1, -1, -1, true)
val (a3, id_x_dup) = sklee_expr_intern_v1(a2, SkleeExprOpV1.SkOpSym, "x", 0, 8, false, -1, -1, -1, true)
arena = a3

val prefix_depth = sklee_common_prefix_depth_v1(
    SkleeConstraintSpineV1(expr_ids: [1, 2, 3]),
    SkleeConstraintSpineV1(expr_ids: [1, 2, 4])
)
var qcache = sklee_query_cache_new_v1()
val (qc1, rec_stale) = sklee_query_cache_record_v1(qcache, 1, 10, 1, 9, "q1", true, 9, true)
val (qc2, rec_bad_sat) = sklee_query_cache_record_v1(qc1, 1, 10, 1, 10, "q2", true, 7, false)
val (qc3, rec_ok) = sklee_query_cache_record_v1(qc2, 1, 10, 1, 10, "q3", true, 9, true)
val (qc4, hit_opt) = sklee_query_cache_lookup_v1(qc3, "q3", true)
qcache = qc4

val capture_eng = "col_avoid={arena.collision_avoided_merges}|prefix={prefix_depth}|stale={qcache.stale_replies_ignored}|quar={qcache.quarantined}"
expect(c_empty.exploration_status == SkleeExplorationStatusV1.EmptyDomain).to_equal(true)
expect(c_admit.exploration_status == SkleeExplorationStatusV1.IncompleteHiddenObligation).to_equal(true)
expect(c_helper.test_helper_rejected).to_equal(true)
expect(c_callee.callee_pre_obligation_flagged).to_equal(true)
expect(b_loop.triggering_limit).to_equal("loop")
expect(b_rec.triggering_limit).to_equal("recursion")
expect(b_mem.triggering_limit).to_equal("memory")
expect(b_live.triggering_limit).to_equal("live_states")
expect(b_both.confirmed_findings).to_equal(1) # explained: confirmed finding preserved alongside timeout
expect(b_both.frontier_pending).to_equal(2) # explained: timeout preserves 2 unexplored frontier states
expect(b_both.cow_sibling_isolated).to_equal(true)
expect(b_gen.exploration_status == SkleeExplorationStatusV1.CompleteWithinDomain).to_equal(true)
expect(id_x != id_c).to_equal(true) # explained: forced hash collision never merges structurally distinct AST nodes
expect(id_x_dup).to_equal(id_x)
expect(arena.collision_avoided_merges).to_be_greater_than(0)
expect(prefix_depth).to_equal(2) # explained: constraint spines [1,2,3] and [1,2,4] share 2 prefix nodes
expect(rec_stale).to_equal(false)
expect(rec_bad_sat).to_equal(false)
expect(rec_ok).to_equal(true)
expect(hit_opt.is_some()).to_equal(true)
expect(qcache.stale_replies_ignored).to_equal(1) # explained: mismatched epoch reply is dropped without caching
expect(qcache.quarantined).to_equal(1) # explained: invalid SAT model reply is quarantined
expect(capture_eng).to_contain("prefix=2|stale=1|quar=1")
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

## Provenance

Source: `test/01_unit/lib/trace/sklee_scalar_and_profile_spec.spl`; SHA-256: `a364978bcbaa0d4a6d84aa9e9bb9fa8ea3f258582bb89f80eb5892b3e63da641`.
