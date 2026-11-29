# BuildRunner ready selection under blocked manifest order, 2026-11-29

This benchmark exercises PERF-09 from the [performance recovery plan](../../05_design/compiler/perf/compiler_bootstrap_build_runner_performance_recovery.md). The fixture generates N independent leaves, N tasks that depend on a final gate, and that gate. It moves the blocked tasks before or after the independent leaves while keeping the graph and receipt sequence the same. Each sample admits the leaves in order, completes the gate, and verifies that the first blocked task becomes ready. A single slot makes each ready call request one task.

| Input | Value |
|---|---|
| Baseline revision | `b897ed510bdb1e93850cfe831d5110ff4a7ba2ed` |
| Producer | Admitted AArch64 Stage 2, source pin `38cb1016a31f` |
| Producer SHA-256 | `c7c151462a203bc700d3793c65e917b6df0119efa54a058dccf486c3707b05a0` |
| Backend and runtime | LLVM, hosted C, shared Linux AArch64 host |
| Fixture | [buildrunner_ready_order.spl](../../../test/05_perf/fixtures/buildrunner_ready_order.spl) |
| Fixture SHA-256 | `2e621590810505916d6ce50e47a387332312cd3e31cc716926a13c25f4aad1db` |
| Baseline executable SHA-256 | `e9047b1c85647c6764cedaf542d0374314c79528ebf7ef449cd35c3c9387dc28` |
| Baseline CSV SHA-256 | `5d7b1c7ac4a45853b83f963c5bbfdbb37d92ba38eabea83a03377e383fb1de04` |

| N task pairs | Median before leaves (ms) | Median after leaves (ms) |
|---:|---:|---:|
| 32 | 1.817 | 0.105 |
| 64 | 8.039 | 0.284 |
| 128 | 32.825 | 0.606 |

Each median covers five samples that alternate which order runs first. The timed region contains only calls to `task_runner_ready` for the N leaves and the gate. Graph validation, dispatch, receipt admission, and output verification checks run outside the timed region. The full baseline fixture took 1.88 seconds with a 459,544 KiB peak RSS.

The prefix case visits the same N blocked rows for all N leaf selections and again before issuing the gate. These scans account for N × (N+1) dependency checks in the prefix case. In the suffix case, the cursor reaches each leaf before the blocked rows and crosses those rows once when selecting the gate.

## Paired ready-index comparison

The candidate source is `36eeb6d108dc4beb47f1371d866c0bd59371811e`, with executable SHA-256 `af03066d980c05dd128b49e05ba30f084f821cac86c86bea2c08c6162a32c80e`. Both executables used the same fixture, producer, target, and runtime. Six process pairs alternated execution order. Each process collected five samples at each size, yielding 30 samples per size and layout. The p95 uses the nearest-rank method.

| N task pairs | Layout | Baseline p50 / p95 (ms) | Ready index p50 / p95 (ms) |
|---:|---|---:|---:|
| 32 | Blocked first | 1.7641 / 1.9689 | 0.0491 / 0.0655 |
| 32 | Blocked later | 0.1224 / 0.1744 | 0.0529 / 0.0641 |
| 64 | Blocked first | 8.2040 / 14.8425 | 0.1330 / 0.1535 |
| 64 | Blocked later | 0.2988 / 0.3233 | 0.1349 / 0.1463 |
| 128 | Blocked first | 33.5503 / 79.8438 | 0.2930 / 0.3151 |
| 128 | Blocked later | 0.6203 / 0.7209 | 0.2977 / 0.3175 |

The median whole-process time fell from 1.89 s to 1.635 s. The maximum individual process RSS across the six executions fell from 459,612 KiB to 403,240 KiB. Each execution completed the receipt and selection assertions. A separate native probe exercised cache-plus-worker completion, retry, recovery, and both keep-going policies. These measurements cover the synthetic scheduler fixture. Representative BuildRunner and bootstrap wall times remain pending.

## Reproduce

Use the admitted producer, runtime capsule, and LLVM invocation from the [manifest lookup measurement](native_file_worker_reuse_lookup_2026-11-29.md#reproduce). Check out the baseline revision and copy the current fixture to a scratch directory as `ready_scan.spl`. Replace the example input and binary names with `ready_scan.spl` and `ready_scan`. Use a separate scratch cache for any candidate. Run the executable with stdout captured as CSV and measure peak RSS of the entire invocation with `/usr/bin/time`.
