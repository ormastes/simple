# Backend Host Static + DynLib Policy (SimpleOS)

Status: **Verified PASS on macOS arm64 (`4 examples, 0 failures`, `outcome=OK`)**.

| Tests | Executed | Passed | Failed | Skipped | Blocked | Dropped |
|------:|---------:|-------:|-------:|--------:|--------:|--------:|
| 4 | 4 | 4 | 0 | 0 | 0 | 0 |

## Purpose and audience

This operator-facing SPipe scenario manual documents the executable system verification for host-only static backend composition, Stage 3/4 dynamic-library build policy, dual-mode (cross-hosted and in-guest self-hosted) backend provider admission, freestanding dynamic loading, and baremetal spy drain contracts on SimpleOS (`x86_64`, `aarch64`, `riscv64`).

Executable source:
- [`test/03_system/app/compiler/feature/backend_host_static_dynlib_simpleos_spec.spl`](../../../../../test/03_system/app/compiler/feature/backend_host_static_dynlib_simpleos_spec.spl)

## Verification summary

Verified via Simple interpreter test runner on macOS arm64 inside an isolated overlay:
- Verdict: `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0`
- Exit status: `0`

## Scenarios

### REQ-HOST-DYN-SIMPLEOS-001 — Stage 3 native host link policy across all 3 SimpleOS CPU profiles

1. Run `sh scripts/bootstrap/stage3-native-host-link-policy.shs --simulate-host=<profile> --print-env` for `simpleos-x86_64`, `simpleos-aarch64`, and `simpleos-riscv64`.
   - Expected: exit code `0`.
   - Expected: `STAGE3_RESOLVED_TARGET` resolves to `x86_64-unknown-simpleos`, `aarch64-unknown-simpleos`, and `riscv64gc-unknown-simpleos`.
   - Expected: `SIMPLE_STAGE3_STATIC_PRIMITIVE_ARCHIVE` resolves to `libsimple-primitive-simpleos-x86_64.a`, `libsimple-primitive-simpleos-aarch64.a`, and `libsimple-primitive-simpleos-riscv64.a`.
   - Expected: `SIMPLE_STAGE3_LIB_DYNLIB="1"` and `SIMPLE_STAGE3_NATIVE_HOST_MATCH="1"`.
2. Evaluate `resolve_backend_composition_mode_v1("", "1")` and `format_backend_composition_receipt_v1(backend_composition_receipt_v1("host-only", "llvm-cranelift", false))`.
   - Expected: mode resolves to `"host-only"` and receipt reports `composition_mode: host-only` and `optional_static_backends_installed: false`.
3. Run `stage3-native-host-link-policy.shs --simulate-host=simpleos-x86_64 --target=riscv64gc-unknown-simpleos --check`.
   - Expected: non-zero exit code with `STAGE3-E-NATIVE-HOST-MISMATCH` (`native_host_match=false`).

### REQ-HOST-DYN-SIMPLEOS-002 — Stage 3/4 `build-phase3-phase4.sh --path-check` across SimpleOS CPUs

1. Run `sh scripts/bootstrap/build-phase3-phase4.sh --path-check --phase=all --simulate-host=simpleos-<cpu>` for `x86_64`, `aarch64`, and `riscv64`.
   - Expected: exit code `0`.
   - Expected: output includes `step=verify-dynlib-units-no-extra-backends`, `step=cli-debug-xray`, and `step=cli-release`.
   - Expected: summary line `PATH_SUMMARY|script=build-phase3-phase4.sh|platform=simpleos|cpu=<cpu>|target=<triple>|actions=14|status=PASS` (14 actions).

### REQ-HOST-DYN-SIMPLEOS-003 — Dual-mode SimpleOS provider admission (cross-hosted & in-guest self-hosted)

1. **Cross-hosted mode:**
   - Emit provider sidecars for `aarch64-apple-darwin` and `x86_64-unknown-linux-gnu` and admit via `provider_gate(..., host_triple)` (`""`).
   - Validate `BackendPluginRequestV1` targeting `riscv64gc-unknown-simpleos` (`rv64gc`, `BackendRole.CompilerAot`, `BackendCapability.ObjectEmit` + `BackendCapability.CrossTarget`) via `validate_backend_plugin_request`.
2. **In-guest self-hosted mode:**
   - Present a Linux `.so` sidecar (`x86_64-unknown-linux-gnu`) to `provider_gate` with `host_triple = "riscv64gc-unknown-simpleos"`.
   - Expected: fails closed with `SPL-PROVIDER-ABI-001` (`triple-mismatch`).
   - Present a matching `riscv64gc-unknown-simpleos` sidecar to `provider_gate` with `host_triple = "riscv64gc-unknown-simpleos"` -> admitted (`""`).

### REQ-HOST-DYN-SIMPLEOS-004 — Freestanding loader, baremetal spy drain, and compiler lowering gap

1. Inspect `src/lib/nogc_sync_mut/sffi/guest_dlopen.spl` via `file_read`:
   - Expected: defines `struct DlopenResult:`, `pub fn guest_dlopen(path: text) -> DlopenResult:`, `pub fn guest_dlsym(...)`, and `pub fn guest_dlclose(...)`.
2. Inspect `src/lib/nogc_sync_mut/trace/bm_spy_drain_v1.spl` and `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl` via `file_read`:
   - Expected: `pub class BmSpyDrainV1:` with `me drain() -> Result<[TraceEventV1], TraceFailureV1>:` and `XraySpyV1` `me ingest(events: [TraceEventV1]) -> Result<i64, TraceFailureV1>:`.
3. Evaluate `trace_build_route_v1` on `riscv64gc-unknown-simpleos`:
   - Expected: `Dynamic` (LLVM) and `AlwaysOn` (Simple) fail closed with `Err(TraceFailureV1.UnsupportedTarget)` (tracking the SimpleOS compiler lowering gap), while `TraceInstrumentationV1.Off` succeeds with `TraceBuildRouteKindV1.Off`.
