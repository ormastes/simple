# Redacted Service Diagnostic Bundle & Spy-On/Off Parity

> Verifies Gate 4 long-running service observability and redaction guarantees: 1. Two matched bounded-channel request/response service loops (Spy-off vs. Spy-on) execute over `bounded_typed_channel<i64>(8)` under deliberate burst overload and simulated client-disconnect error recovery, producing identical `requests_completed` and `result_checksum` values. 2. Both runs emit canonical `simple-service-diag-bundle/1` SDN diagnostic bundles that redact injected Bearer tokens, URL userinfo, `api_key=` secrets, and host user home prefixes while retaining `build_id`, `runtime_family`, and actionable stack frames (`at src/app/service/handler.spl:88 [E-SVC-CANCELLED]`). 3. `compare_spy_on_off_v1` verifies matched-binary Spy-off vs. Spy-on parity and fails closed when `build_id` or `result_checksum` diverges.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Redacted Service Diagnostic Bundle & Spy-On/Off Parity

Verifies Gate 4 long-running service observability and redaction guarantees: 1. Two matched bounded-channel request/response service loops (Spy-off vs. Spy-on) execute over `bounded_typed_channel<i64>(8)` under deliberate burst overload and simulated client-disconnect error recovery, producing identical `requests_completed` and `result_checksum` values. 2. Both runs emit canonical `simple-service-diag-bundle/1` SDN diagnostic bundles that redact injected Bearer tokens, URL userinfo, `api_key=` secrets, and host user home prefixes while retaining `build_id`, `runtime_family`, and actionable stack frames (`at src/app/service/handler.spl:88 [E-SVC-CANCELLED]`). 3. `compare_spy_on_off_v1` verifies matched-binary Spy-off vs. Spy-on parity and fails closed when `build_id` or `result_checksum` diverges.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-005 |
| Category | Runtime, Diagnostics & Observability |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/lib/concurrent/service_diag_bundle_and_spy_parity_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies Gate 4 long-running service observability and redaction guarantees:
1. Two matched bounded-channel request/response service loops (Spy-off vs.
   Spy-on) execute over `bounded_typed_channel<i64>(8)` under deliberate burst
   overload and simulated client-disconnect error recovery, producing identical
   `requests_completed` and `result_checksum` values.
2. Both runs emit canonical `simple-service-diag-bundle/1` SDN diagnostic
   bundles that redact injected Bearer tokens, URL userinfo, `api_key=` secrets,
   and host user home prefixes while retaining `build_id`, `runtime_family`,
   and actionable stack frames (`at src/app/service/handler.spl:88 [E-SVC-CANCELLED]`).
3. `compare_spy_on_off_v1` verifies matched-binary Spy-off vs. Spy-on parity
   and fails closed when `build_id` or `result_checksum` diverges.

## Syntax
```simple
use std.nogc_sync_mut.concurrent.typed_channel.{
    bounded_typed_channel, CheckedSendError, TryRecvError
}
use std.nogc_sync_mut.trace.service_diag_bundle_v1.{
    ServiceResourceSnapshotV1,
    build_service_diag_bundle_v1,
    format_service_diag_bundle_sdn_v1,
    compare_spy_on_off_v1,
    format_spy_comparison_sdn_v1
}
```

## Operator workflow
```bash
bin/simple test test/03_system/lib/concurrent/service_diag_bundle_and_spy_parity_spec.spl
```

## Compatibility and limitations
Runs two deterministic bounded-channel service loops in-process and persists
the generated SDN bundles inside an isolated `secure_temp_dir` that is removed
before each scenario completes.

## Scenarios

### Redacted service diagnostic bundle and Spy-on/off parity

#### matched Spy-off vs Spy-on bounded service runs

#### emits redacted SDN diagnostic bundles and passes matched Spy comparison

- Run matched bounded service loops with Spy disabled and Spy enabled
   - Expected: off_events equals `0`
   - Expected: on_events equals `80`
   - Expected: off_completed equals `79`
   - Expected: on_completed equals `off_completed`
   - Expected: on_checksum equals `off_checksum`
- Build redacted ServiceDiagBundleV1 SDN records containing injected secrets and actionable stack frames
- Write both redacted SDN bundles to an isolated temporary directory and inspect contents
   - Expected: file_write(off_path, off_sdn) is true
   - Expected: file_write(on_path, on_sdn) is true
   - Expected: dir_remove_all(scope) is true
   - Expected: sdn_text does not contain `tok-secret-bearer-77`
   - Expected: sdn_text does not contain `svcuser:superpass99`
   - Expected: sdn_text does not contain `key-leak-551`
   - Expected: sdn_text does not contain `/home/operator/`
- Verify matched Spy comparison succeeds and mismatched bundles fail closed
   - Expected: cmp.matched is true
   - Expected: cmp.rss_delta_kib equals `256`
   - Expected: cmp.alloc_delta equals `4`
   - Expected: compare_spy_on_off_v1(off_bundle, bad_build).matched is false
   - Expected: compare_spy_on_off_v1(off_bundle, bad_checksum).matched is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 120 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run matched bounded service loops with Spy disabled and Spy enabled")
val (off_completed, off_checksum, off_events) = _run_bounded_service_loop(80, false)
val (on_completed, on_checksum, on_events) = _run_bounded_service_loop(80, true)
expect(off_events).to_equal(0)
expect(on_events).to_equal(80)
expect(off_completed).to_equal(79)
expect(on_completed).to_equal(off_completed)
expect(on_checksum).to_equal(off_checksum)

step("Build redacted ServiceDiagBundleV1 SDN records containing injected secrets and actionable stack frames")
val off_bundle = build_service_diag_bundle_v1(
    "build-simple-1.0.0-rc1-svc",
    "nogc_sync_mut",
    "x86_64-unknown-linux-gnu",
    false,
    "healthy_after_cancel Bearer tok-secret-bearer-77",
    off_completed,
    off_checksum,
    ServiceResourceSnapshotV1(
        rss_kib: 8192,
        open_fds: 10,
        live_allocations: 0,
        active_threads: 2,
        active_fibers: 4,
        worker_exits: 0,
        queue_depth: 0,
        queue_capacity: 8
    ),
    ["at /home/operator/workspace/src/app/service/handler.spl:88 [E-SVC-CANCELLED]"],
    ["peer https://svcuser:superpass99@internal.svc/rpc?api_key=key-leak-551&mode=drain"]
)
val on_bundle = build_service_diag_bundle_v1(
    "build-simple-1.0.0-rc1-svc",
    "nogc_sync_mut",
    "x86_64-unknown-linux-gnu",
    true,
    "healthy_after_cancel Bearer tok-secret-bearer-77",
    on_completed,
    on_checksum,
    ServiceResourceSnapshotV1(
        rss_kib: 8448,
        open_fds: 10,
        live_allocations: 4,
        active_threads: 2,
        active_fibers: 4,
        worker_exits: 0,
        queue_depth: 0,
        queue_capacity: 8
    ),
    ["at /home/operator/workspace/src/app/service/handler.spl:88 [E-SVC-CANCELLED]"],
    ["peer https://svcuser:superpass99@internal.svc/rpc?api_key=key-leak-551&mode=drain"]
)

val off_sdn = format_service_diag_bundle_sdn_v1(off_bundle)
val on_sdn = format_service_diag_bundle_sdn_v1(on_bundle)

step("Write both redacted SDN bundles to an isolated temporary directory and inspect contents")
val scope = match secure_temp_dir(get_temp_dir(), "simple-svc-diag-"):
    Ok(path): path
    Err(reason):
        fail("secure_temp_dir failed: " + reason)
        ""
val off_path = scope + "/bundle_off.sdn"
val on_path = scope + "/bundle_on.sdn"
expect(file_write(off_path, off_sdn)).to_equal(true)
expect(file_write(on_path, on_sdn)).to_equal(true)
val off_disk = file_read(off_path)
val on_disk = file_read(on_path)
expect(dir_remove_all(scope)).to_equal(true)

for sdn_text in [off_disk, on_disk]:
    expect(sdn_text).to_contain(SERVICE_DIAG_BUNDLE_SCHEMA_V1)
    expect(sdn_text).to_contain("build_id: \"build-simple-1.0.0-rc1-svc\"")
    expect(sdn_text).to_contain("runtime_family: \"nogc_sync_mut\"")
    expect(sdn_text).to_contain("src/app/service/handler.spl:88 [E-SVC-CANCELLED]")
    expect(sdn_text).to_contain("[REDACTED]")
    expect(sdn_text).to_contain("<home>/")
    expect(sdn_text.contains("tok-secret-bearer-77")).to_equal(false)
    expect(sdn_text.contains("svcuser:superpass99")).to_equal(false)
    expect(sdn_text.contains("key-leak-551")).to_equal(false)
    expect(sdn_text.contains("/home/operator/")).to_equal(false)

step("Verify matched Spy comparison succeeds and mismatched bundles fail closed")
val cmp = compare_spy_on_off_v1(off_bundle, on_bundle)
expect(cmp.matched).to_equal(true)
expect(cmp.rss_delta_kib).to_equal(256)
expect(cmp.alloc_delta).to_equal(4)
val cmp_sdn = format_spy_comparison_sdn_v1(cmp)
expect(cmp_sdn).to_contain(SERVICE_SPY_COMPARE_SCHEMA_V1)
expect(cmp_sdn).to_contain("matched: true")

val bad_build = ServiceDiagBundleV1(
    schema: on_bundle.schema,
    build_id: "build-different",
    runtime_family: on_bundle.runtime_family,
    target_triple: on_bundle.target_triple,
    spy_enabled: true,
    status: on_bundle.status,
    requests_completed: on_bundle.requests_completed,
    result_checksum: on_bundle.result_checksum,
    resources: on_bundle.resources,
    redacted_trace_lines: on_bundle.redacted_trace_lines,
    redacted_notes: on_bundle.redacted_notes
)
expect(compare_spy_on_off_v1(off_bundle, bad_build).matched).to_equal(false)

val bad_checksum = ServiceDiagBundleV1(
    schema: on_bundle.schema,
    build_id: on_bundle.build_id,
    runtime_family: on_bundle.runtime_family,
    target_triple: on_bundle.target_triple,
    spy_enabled: true,
    status: on_bundle.status,
    requests_completed: on_bundle.requests_completed,
    result_checksum: on_bundle.result_checksum + 1,
    resources: on_bundle.resources,
    redacted_trace_lines: on_bundle.redacted_trace_lines,
    redacted_notes: on_bundle.redacted_notes
)
expect(compare_spy_on_off_v1(off_bundle, bad_checksum).matched).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
