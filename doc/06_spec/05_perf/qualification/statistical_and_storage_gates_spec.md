# Statistical and Storage Qualification Gates Spec

> Verifies the fail-closed 4-axis qualification gates (`peer-qualification-v2`),

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Statistical and Storage Qualification Gates Spec

Verifies the fail-closed 4-axis qualification gates (`peer-qualification-v2`),

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PERF-Q2-HARNESS |
| Category | Performance / Qualification Harness |
| Difficulty | 4/5 |
| Status | Active |
| Requirements | doc/03_plan/compiler/perf/simple_performance_and_resource_qualification_plan_2026-12-07.md |
| Plan | doc/03_plan/agent_tasks/simple_performance_and_resource_qualification_carbon.md |
| Design | doc/05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md |
| Research | N/A |
| Source | `test/05_perf/qualification/statistical_and_storage_gates_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Verifies the fail-closed 4-axis qualification gates (`peer-qualification-v2`),
30-block paired confidence interval adjudication, storage/startup closure
invariants, tier-fallback/checksum invalidation, and machine-counted coverage
counters emitted by `scripts/perf/run-carbon-96-matrix.shs`.
Category: Testing. Audience: compiler/runtime perf maintainers and release gates.

## Overview

A release qualification claim requires all four axes (Performance, Memory,
Storage, Startup) to pass without hiding losing mandatory rows behind geometric
averages, without coercing null/unsupported OS/hardware counters to `0`, without
accepting fewer than `30` paired blocks for a statistical win/match, and without
admitting silent tier fallbacks or wrong checksums.

### Four-Axis Qualification Rules

| Axis | Primary Counters | Fail-Closed Rule |
|------|------------------|------------------|
| Performance | `p50_us`, `p95_us` | Both p50 and p95 within match band (`<= 1050` per-mille) and `samples >= 30` |
| Memory | `peak_rss_kib`, `private_kib`, `post_drain_kib` | Null counters require non-empty `unavailable_reason` and stay `missing`, never `0` |
| Storage | `binary_bytes`, `closure_bytes` | Both executable and full runtime closure checked independently (`<= 1050` per-mille) |
| Startup | `startup_p50_us`, `startup_p95_us` | Launch median and p95 tail gated independently with `samples >= 30` |

### Invalidation & Aggregation Precedence

1. `invalid`: wrong checksum, `checksum_ok == false`, `requested_tier != actual_tier`, non-`"none"` `fallback_reason`, or null counter without `unavailable_reason`.
2. `loss`: any mandatory row exceeds its axis budget; never masked by winning rows.
3. `missing`: any mandatory counter is `null` (with valid `unavailable_reason`) or peer row is unavailable.
4. `inconclusive`: `samples < 30` or 95% paired confidence interval straddles the equivalence threshold.
5. `match`: all mandatory counters within equivalence band (`950..1050` per-mille).
6. `win`: all mandatory counters strictly below `win_below_permille` (`< 950` per-mille) and 95% CI upper bound `< 1000`.

### Carbon-96 Machine-Counted Coverage Counters

`scripts/perf/run-carbon-96-matrix.shs` reports six distinct counters in both
SDN and JSON receipts without inflating counts across duplicate producers or
retries:

- `catalog_defined`: fixed catalog denominator (`96`).
- `executable_cases`: unique `item_id` entries wired and emitted in the run.
- `run_cases`: unique `item_id` entries where at least one producer executed.
- `correct_cases`: unique `item_id` entries with passing checksum and zero failures.
- `peer_comparable_cases`: unique `item_id` entries with both Simple and peer passing rows.
- `current_release_cases`: unique `item_id` entries passing on `simple-selfhost-native` only.

## Examples

### Fail-Closed 4-Axis Adjudication
```simple
val receipt = parse_peer_qualification_v2(receipt_text)
val verdict = adjudicate_four_axes_v2(receipt, "simple-selfhost-native", "c-gcc-o3", default_qualification_policy_v2())
expect(verdict.passed).to_equal(true)
```

### Paired-Block 95% Confidence Gate (Minimum 30 Blocks)
```simple
val stats = compute_paired_block_stats_v2(simple_us, peer_us, 30, 950, 1050)
expect(stats.verdict).to_equal("win")
```

### Carbon-96 Machine Coverage Inspection
```simple
val receipt = file_read(GATE_SMOKE_OUT)
expect(receipt).to_contain("catalog_defined: 96")
expect(receipt).to_contain("current_release_cases:")
```

## Compatibility and limitations

- Pure-Simple integer fixed-point per-mille arithmetic (`i64`) avoids floating-point drift across hosts.
- Execution of the Carbon-96 `--axis libs --smoke` test launches a real shell sub-process and deletes its temporary receipt afterward.

## Verification guidance and troubleshooting

- `tier-fallback:` — verify the requested tier (`llvm-aot`, `cranelift-jit`) matches `actual_tier`.
- `missing-unavailable-reason:` — every `null` counter must carry a non-empty `unavailable_reason`.
- `insufficient-paired-blocks:` — ensure at least 30 paired blocks are collected before claiming parity or a win.

## Operator workflow
1. Run the unit receipt contract:
   `SIMPLE_LIB=$PWD/src bin/local/simple test test/01_unit/lib/perf/peer_receipt_spec.spl --mode=interpreter`
2. Run this qualification spec:
   `SIMPLE_LIB=$PWD/src bin/local/simple test test/05_perf/qualification/statistical_and_storage_gates_spec.spl --mode=interpreter`
3. Generate the SPipe manual:
   `SIMPLE_LIB=$PWD/src bin/local/simple spipe-docgen test/05_perf/qualification/statistical_and_storage_gates_spec.spl --output doc/06_spec --no-index`

## Scenarios

### Statistical and Storage Qualification Gates (peer-qualification-v2)

#### Four-axis fail-closed aggregation and null-reason preservation

#### preserves individual mandatory losses and null-reason counters during aggregation

- Verify four-axis aggregation preserves individual losses and null-reason counters
   - Expected: parsed.error equals ``
   - Expected: parsed.rows[4].private_kib.is_none() is true
   - Expected: parsed.rows[4].post_drain_kib.is_some() is true
   - Expected: parsed.rows[4].post_drain_kib! equals `0`
   - Expected: verdict.passed is false
   - Expected: verdict.overall_status equals `loss`
   - Expected: verdict.performance.status equals `loss`
   - Expected: verdict.performance.mandatory_wins equals `2`
   - Expected: verdict.performance.mandatory_losses equals `1`
   - Expected: verdict.performance.worst_workload equals `a03_sieve`
   - Expected: verdict.performance.losing_rows.len() equals `1`
   - Expected: verdict.memory.status equals `loss`
   - Expected: verdict.memory.missing_rows.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify four-axis aggregation preserves individual losses and null-reason counters")
val loss_receipt = make_v2_header() +
    "    a01_recurrence, simple-selfhost-native, c-gcc-o3, fresh-process, complete, llvm-aot, llvm-aot, none, \"a01=1\", true, true, 30, 800, 840, 1200, 900, 0, 22000, 22000, 1000, 1100, \"none\"\n" +
    "    a01_recurrence, c-gcc-o3, self, fresh-process, complete, native, native, none, \"a01=1\", true, true, 30, 1000, 1050, 1200, 900, 0, 24000, 24000, 1000, 1100, \"none\"\n" +
    "    a03_sieve, simple-selfhost-native, c-gcc-o3, fresh-process, complete, llvm-aot, llvm-aot, none, \"a03=78498\", true, true, 30, 3200, 3400, 1800, 1500, 0, 24000, 24000, 1000, 1100, \"none\"\n" +
    "    a03_sieve, c-gcc-o3, self, fresh-process, complete, native, native, none, \"a03=78498\", true, true, 30, 1000, 1050, 1200, 900, 0, 24000, 24000, 1000, 1100, \"none\"\n" +
    "    a15_fib32, simple-selfhost-native, c-gcc-o3, fresh-process, complete, llvm-aot, llvm-aot, none, \"a15=2178309\", true, true, 30, 850, 880, 1200, null, 0, 22000, 22000, 1000, 1100, \"smaps-rollup-denied\"\n" +
    "    a15_fib32, c-gcc-o3, self, fresh-process, complete, native, native, none, \"a15=2178309\", true, true, 30, 1000, 1050, 1200, 900, 0, 24000, 24000, 1000, 1100, \"none\"\n"
val parsed = parse_peer_qualification_v2(loss_receipt)
expect(parsed.error).to_equal("")
expect(parsed.rows[4].private_kib.is_none()).to_equal(true)
expect(parsed.rows[4].post_drain_kib.is_some()).to_equal(true)
expect(parsed.rows[4].post_drain_kib!).to_equal(0)

val verdict = adjudicate_four_axes_v2(parsed, "simple-selfhost-native", "c-gcc-o3", default_qualification_policy_v2())
expect(verdict.passed).to_equal(false)
expect(verdict.overall_status).to_equal("loss")
expect(verdict.performance.status).to_equal("loss")
expect(verdict.performance.mandatory_wins).to_equal(2)
expect(verdict.performance.mandatory_losses).to_equal(1)
expect(verdict.performance.worst_workload).to_equal("a03_sieve")
expect(verdict.performance.losing_rows.len()).to_equal(1)
expect(verdict.memory.status).to_equal("loss")
expect(verdict.memory.missing_rows.len()).to_equal(1)
expect(verdict.memory.missing_rows[0]).to_contain("smaps-rollup-denied")
```

</details>

#### rejects missing unavailable_reason when any counter is null

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val bad_null = make_v2_header() +
    "    a01, simple-selfhost-native, c-gcc-o3, fresh-process, complete, llvm-aot, llvm-aot, none, \"ok=1\", true, true, 30, 900, 950, 1200, null, 0, 24000, 24000, 1000, 1100, \"none\"\n" +
    "    a01, c-gcc-o3, self, fresh-process, complete, native, native, none, \"ok=1\", true, true, 30, 1000, 1050, 1200, 900, 0, 24000, 24000, 1000, 1100, \"none\"\n"
val verdict = adjudicate_four_axes_v2(parse_peer_qualification_v2(bad_null), "simple-selfhost-native", "c-gcc-o3", default_qualification_policy_v2())
expect(verdict.passed).to_equal(false)
expect(verdict.overall_status).to_equal("invalid")
expect(verdict.performance.reason).to_contain("missing-unavailable-reason")
```

</details>

#### 30-block paired statistical confidence gate

#### requires at least 30 paired blocks before declaring win or match

- Enforce minimum 30 paired blocks for statistical adjudication
   - Expected: under_min.count equals `12`
   - Expected: under_min.verdict equals `inconclusive`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Enforce minimum 30 paired blocks for statistical adjudication")
val s12 = make_paired_samples(12, 850, 5)
val p12 = make_paired_samples(12, 1000, 5)
val under_min = compute_paired_block_stats_v2(s12, p12, 30, 950, 1050)
expect(under_min.count).to_equal(12)
expect(under_min.verdict).to_equal("inconclusive")
expect(under_min.reason).to_contain("insufficient-paired-blocks")
```

</details>

#### adjudicates paired win, equivalence match, straddling inconclusive, and loss at >=30 blocks

<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val p30 = make_paired_samples(30, 1000, 5)
val win_s30 = make_paired_samples(30, 900, 5)
val win_res = compute_paired_block_stats_v2(win_s30, p30, 30, 950, 1050)
expect(win_res.verdict).to_equal("win")
expect(win_res.ci_high_permille).to_be_less_than(1000)

val match_s30 = make_paired_samples(30, 1000, 5)
val match_res = compute_paired_block_stats_v2(match_s30, p30, 30, 950, 1050)
expect(match_res.verdict).to_equal("match")
expect(match_res.ci_low_permille).to_be_greater_than(949)
expect(match_res.ci_high_permille).to_be_less_than(1051)

val noisy_s30 = make_paired_samples(30, 1040, 60)
val noisy_res = compute_paired_block_stats_v2(noisy_s30, p30, 30, 950, 1050)
expect(noisy_res.verdict).to_equal("inconclusive")
expect(noisy_res.reason).to_equal("ci-straddles-threshold")

val slow_s30 = make_paired_samples(30, 1200, 5)
val slow_res = compute_paired_block_stats_v2(slow_s30, p30, 30, 950, 1050)
expect(slow_res.verdict).to_equal("loss")
```

</details>

#### Storage closure, startup tail, and tier fallback gates

#### fails storage when closure_bytes exceeds budget even if binary_bytes matches

- Verify binary_bytes and closure_bytes are gated independently
   - Expected: verdict.passed is false
   - Expected: verdict.storage.status equals `loss`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify binary_bytes and closure_bytes are gated independently")
val bloat = make_v2_header() +
    "    hello, simple-selfhost-native, c-gcc-o3, fresh-process, complete, llvm-aot, llvm-aot, none, \"hello=1\", true, true, 30, 900, 950, 1200, 900, 0, 23000, 48000000, 950, 1000, \"none\"\n" +
    "    hello, c-gcc-o3, self, fresh-process, complete, native, native, none, \"hello=1\", true, true, 30, 1000, 1050, 1200, 900, 0, 24000, 24000, 1000, 1050, \"none\"\n"
val verdict = adjudicate_four_axes_v2(parse_peer_qualification_v2(bloat), "simple-selfhost-native", "c-gcc-o3", default_qualification_policy_v2())
expect(verdict.passed).to_equal(false)
expect(verdict.storage.status).to_equal("loss")
expect(verdict.storage.reason).to_contain("closure_bytes")
```

</details>

#### fails startup when p95 tail exceeds budget even if p50 wins

- Verify startup p50 and p95 tail are gated independently
   - Expected: verdict.passed is false
   - Expected: verdict.startup.status equals `loss`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify startup p50 and p95 tail are gated independently")
val tail = make_v2_header() +
    "    hello, simple-selfhost-native, c-gcc-o3, fresh-process, complete, llvm-aot, llvm-aot, none, \"hello=1\", true, true, 30, 900, 950, 1200, 900, 0, 23000, 23000, 800, 3200, \"none\"\n" +
    "    hello, c-gcc-o3, self, fresh-process, complete, native, native, none, \"hello=1\", true, true, 30, 1000, 1050, 1200, 900, 0, 24000, 24000, 1000, 1050, \"none\"\n"
val verdict = adjudicate_four_axes_v2(parse_peer_qualification_v2(tail), "simple-selfhost-native", "c-gcc-o3", default_qualification_policy_v2())
expect(verdict.passed).to_equal(false)
expect(verdict.startup.status).to_equal("loss")
expect(verdict.startup.reason).to_contain("startup_p95_us")
```

</details>

#### invalidates fast timings when tier fallback or checksum mismatch occurs

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val fallback = make_v2_header() +
    "    a16, simple-selfhost-native, c-gcc-o3, fresh-process, complete, cranelift-jit, execir-interp, jitted-guard-failed, \"ok=1\", true, true, 30, 500, 520, 1000, 800, 0, 20000, 20000, 900, 950, \"none\"\n" +
    "    a16, c-gcc-o3, self, fresh-process, complete, native, native, none, \"ok=1\", true, true, 30, 1000, 1050, 1200, 900, 0, 24000, 24000, 1000, 1050, \"none\"\n"
val verdict = adjudicate_four_axes_v2(parse_peer_qualification_v2(fallback), "simple-selfhost-native", "c-gcc-o3", default_qualification_policy_v2())
expect(verdict.passed).to_equal(false)
expect(verdict.overall_status).to_equal("invalid")
expect(verdict.performance.reason).to_contain("tier-fallback")
```

</details>

#### Carbon-96 harness coverage counters and fixed oracles

#### emits machine-counted coverage fields and uses fib(28) and VERSION-matched CMP-LDR-19

- Verify Carbon-96 harness script oracle fixes and machine-counted receipt fields
   - Expected: code equals `0`
   - Expected: file_exists(GATE_SMOKE_OUT) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify Carbon-96 harness script oracle fixes and machine-counted receipt fields")
val script_src = file_read(HARNESS)
expect(script_src).to_contain("fib28=317811")
expect(script_src).to_contain("Simple v")
expect(script_src).to_contain("catalog_defined")

val (stdout, stderr, code) = process_run("sh", [
    HARNESS, "--axis", "libs", "--smoke", "--runs", "1", "--warmups", "0", "--out", GATE_SMOKE_OUT
])
expect(code).to_equal(0)
expect(file_exists(GATE_SMOKE_OUT)).to_equal(true)
val receipt = file_read(GATE_SMOKE_OUT)
expect(receipt).to_contain("catalog_defined: 96")
expect(receipt).to_contain("executable_cases: 2")
expect(receipt).to_contain("run_cases: 2")
expect(receipt).to_contain("correct_cases: 2")
expect(receipt).to_contain("peer_comparable_cases: 2")
expect(receipt).to_contain("current_release_cases:")
val _ = file_delete(GATE_SMOKE_OUT)
```

</details>

#### Native startup spl_init_args and -Wl,--as-needed minimal link pruning

#### wires spl_init_args, --as-needed, --icf=all, --build-id=none, and runtime section splitting across Rust seed and hosted link

- Verify NativeLinkOptions minimal -Wl,--as-needed, --build-id=none, --icf=all, and core-C size-linker policy
   - Expected: default_linked.extra_flags equals `["first"]`
   - Expected: llvm_native_prefers_size_linker_v1(stripped_elf, 1) is true
- Verify Rust seed stubs.rs, native.rs, and runtime_native.c contracts


<details>
<summary>Executable SSpec</summary>

Runnable source: 59 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify NativeLinkOptions minimal -Wl,--as-needed, --build-id=none, --icf=all, and core-C size-linker policy")
var stripped_elf = NativeLinkOptions.default()
stripped_elf.target_triple = "aarch64-unknown-linux-gnu"
stripped_elf.strip_output = true
stripped_elf.runtime_bundle = "core-c"
val linked = llvm_apply_explicit_link_options(NativeLinkConfig.default(), stripped_elf)
expect(linked.extra_flags).to_contain("-Wl,--as-needed")
expect(linked.extra_flags).to_contain("-Wl,--build-id=none")
if host_os() == "linux" and host_arch() == "aarch64":
    expect(linked.extra_flags).to_contain("-Wl,--icf=all")

var cross_stripped = NativeLinkOptions.default()
cross_stripped.target_triple = "riscv64-unknown-freebsd"
cross_stripped.strip_output = true
cross_stripped.runtime_bundle = "core-c"
val cross_linked = llvm_apply_explicit_link_options(NativeLinkConfig.default(), cross_stripped)
expect(cross_linked.extra_flags).to_contain("-Wl,--build-id=none")
expect(cross_linked.extra_flags.contains("-Wl,--icf=all")).to_be(false)

var debug_stripped = NativeLinkOptions.default()
debug_stripped.target_triple = "aarch64-unknown-linux-gnu"
debug_stripped.strip_output = true
debug_stripped.debug = true
debug_stripped.runtime_bundle = "core-c"
val debug_linked = llvm_apply_explicit_link_options(NativeLinkConfig.default(), debug_stripped)
expect(debug_linked.extra_flags).to_contain("-Wl,--as-needed")
expect(debug_linked.extra_flags.contains("-Wl,--build-id=none")).to_be(false)
expect(debug_linked.extra_flags.contains("-Wl,--icf=all")).to_be(false)

var default_opts = NativeLinkOptions.default()
default_opts.libraries = ["LLVM-C.lib"]
default_opts.linker_flags = ["first"]
val default_linked = llvm_apply_explicit_link_options(NativeLinkConfig.default(), default_opts)
expect(default_linked.extra_flags).to_equal(["first"])

if host_os() == "linux":
    expect(llvm_native_prefers_size_linker_v1(stripped_elf, 1)).to_equal(true)

step("Verify Rust seed stubs.rs, native.rs, and runtime_native.c contracts")
val stubs_src = file_read("src/compiler_rust/compiler/src/linker/native_binary/stubs.rs")
expect(stubs_src).to_contain("spl_init_args(argc, argv);")
expect(stubs_src).to_contain("scan_object_reloc_requirements")
expect(stubs_src).to_contain("is_cli_args_symbol")
expect(stubs_src.contains("__attribute__((weak)) void rt_set_args(int argc, char** argv) {")).to_be(false)

val native_rs = file_read("src/compiler_rust/compiler/src/linker/native.rs")
expect(native_rs).to_contain("\"--as-needed\"")
expect(native_rs).to_contain("\"--no-as-needed\"")
expect(native_rs).to_contain("\"--build-id=none\"")
expect(native_rs).to_contain("\"--icf=all\"")

val rt_c = file_read("src/runtime/runtime_native.c")
expect(rt_c).to_contain("SPL_BSS_SECTION(\"spl_startup_args\")")
expect(rt_c).to_contain("SPL_DATA_SECTION(")
expect(rt_c).to_contain("SPL_RODATA_SECTION(")
expect(rt_c).to_contain("SPL_TEXT_SECTION(")
expect(rt_c).to_contain("SPL_BSS_SECTION(\"spl_enum_names\")")
expect(rt_c).to_contain("SPL_BSS_SECTION(\"spl_enum_intern\")")
expect(rt_c).to_contain("rt_core_push_array_elements")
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


## Related Documentation

- **Requirements:** `doc/03_plan/compiler/perf/simple_performance_and_resource_qualification_plan_2026-12-07.md`
- **Plan:** `doc/03_plan/agent_tasks/simple_performance_and_resource_qualification_carbon.md`
- **Design:** `doc/05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md`


</details>
