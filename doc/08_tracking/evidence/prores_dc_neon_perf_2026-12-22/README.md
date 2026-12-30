# Weighted DC-only batch timings on GB10

Three native processes ran 12 paired blocks per size. The optimization-level-3 benchmark measures the scalar and packed AArch64 NEON paths including array construction and packing. It compares returned samples outside the timed calls.

| Elements | Scalar p50 (ns) | NEON p50 (ns) | NEON/scalar p50 | NEON/scalar p95 |
|---:|---:|---:|---:|---:|
| 64 | 4376 | 5984 | 1.367 | 1.126 |
| 4096 | 204969 | 293634 | 1.433 | 1.428 |
| 4099 | 205633 | 296369 | 1.441 | 1.426 |

Retain scalar selection for this workload. Measurements cover prevalidated weighted DC coefficients. They exclude entropy decoding and presentation. The 4096-element p95 ratio was particularly noisy (one-sided bootstrap upper bound 15.730).

Recompute from repository root with `python3 test/05_perf/media/prores_dc_batch/summarize.py doc/08_tracking/evidence/prores_dc_neon_perf_2026-12-22/session*.sdn`.
