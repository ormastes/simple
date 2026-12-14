# WM Trace Ring, Long-Run Acceptance & Provenance Harness

**Source Spec:** [wm_trace_and_long_run_acceptance_spec.spl](../../../../test/01_unit/os/compositor/wm_trace_and_long_run_acceptance_spec.spl)  
**Requirements:** `REQ-SOC-001`, `REQ-SOC-002`, `REQ-SOC-003`, `REQ-SOC-004`, `NFR-SOC-005`, `NFR-SOC-006`  
**Status:** Complete (`0 stubs`)

## Overview

Validates the M0 measurement infrastructure implemented for SimpleOS desktop
qualification:

1. **12-Stage Bounded Trace Ring (`WmTraceRing`):** Preallocated circular trace storage, strict monotonic 12-stage timing check (`ingress -> display_handoff`), batch drain, and fail-closed `trace_valid() == false` when `overflow_count > 0`.
2. **Long-Run 600-Frame Acceptance (`WmLongRunAcceptance`):** Exact nearest-rank `p50/p95/p99/max` computation, distinct-present FPS calculation, validation of **all** consecutive 200-frame windows (rejecting mid-run spikes hidden behind overall averages), trailing-50 live-memory slope check, and `tcg` vs `kvm` separation.
3. **Qualification Bundle Writer (`WmQualificationBundle`):** Emits SHA-256 hashed `manifest.sdn`, `timings.sdn`, `trace_summary.sdn`, `memory_series.sdn`, and `verdict.sdn` files.
4. **Provenance Evaluator & 16-Row DPI Matrix:** Verifies all 7 performance row schemas, all `4 x 4 = 16` DPI x viewport layout rows, and all 17 negative rejection cases (`seed-provenance`, `fabricated-samples`, `silent-fallback`, budget breaches, etc.).
