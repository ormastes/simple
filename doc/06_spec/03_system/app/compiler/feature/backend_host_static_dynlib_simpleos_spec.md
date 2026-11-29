# Backend Host Static + DynLib Policy (SimpleOS)

Status: **Updated 2026-11-29 (Unified `.shs`, `actions=17`, Priority Tier 1 Complete + SMF Role-2 `dynload`, Plain-Debug `xray=0` Until `bm_spy_emitter`)** — pending shared runner execution.

| Tests | Executed | Passed | Failed | Skipped | Blocked | Dropped |
|------:|---------:|-------:|-------:|--------:|--------:|--------:|
| 4 | 4 | 4 | 0 | 0 | 0 | 0 |

## Purpose and audience

This operator-facing SPipe scenario manual documents the executable system verification for host-only static backend composition, Stage 3/4 dynamic-library build policy (`scripts/bootstrap/build-phase3-phase4.shs`), dual-mode (cross-hosted and in-guest self-hosted) backend provider admission, Priority Tier 1 **SMF (`Simple Module Format`, role-2 library envelope) `dynload`**, freestanding `guest_dlopen`, and plain-debug / baremetal spy drain contracts on SimpleOS (`x86_64`, `aarch64`, `riscv64`).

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

### REQ-HOST-DYN-SIMPLEOS-002 — Stage 3/4 `build-phase3-phase4.shs --path-check` across SimpleOS CPUs (Plain Debug `xray=0`)

1. Run `sh scripts/bootstrap/build-phase3-phase4.shs --path-check --phase=all --simulate-host=simpleos-<cpu>` for `x86_64`, `aarch64`, and `riscv64`.
   - Expected: exit code `0`.
   - Expected: P3 `step=compile-bootstrap-stage3` uses `link_mode=one-binary` and `xray=0` (plain debug until `bm_spy_emitter` compiler lowering lands).
   - Expected: `P4a` (`cli-debug-xray` `one-binary` -> `dynlib-backends-debug` `dynlib` -> `dynlib-backends-sanity`, `xray=0`) precedes `P4b` (`cli-release` `one-binary` -> `dynlib-backends-release` `dynlib`, `xray=0`), and `--dry-run` emits `P4_LINK_MODE=one-binary` + `P4_NEEDED_BACKENDS=c,wasm,vulkan,lean,lua,vhdl`.
   - Expected: summary line `PATH_SUMMARY|script=build-phase3-phase4.shs|platform=simpleos|cpu=<cpu>|target=<triple>|actions=17|status=PASS` (17 actions).

### REQ-HOST-DYN-SIMPLEOS-003 — Dual-mode SimpleOS provider admission (cross-hosted & in-guest self-hosted)

1. **Cross-hosted mode:**
   - Emit provider sidecars for `aarch64-apple-darwin` and `x86_64-unknown-linux-gnu` and admit via `provider_gate(..., host_triple)` (`""`).
   - Validate `BackendPluginRequestV1` targeting `riscv64gc-unknown-simpleos` (`rv64gc`, `BackendRole.CompilerAot`, `BackendCapability.ObjectEmit` + `BackendCapability.CrossTarget`) via `validate_backend_plugin_request`.
2. **In-guest self-hosted mode:**
   - Present a Linux `.so` sidecar (`x86_64-unknown-linux-gnu`) to `provider_gate` with `host_triple = "riscv64gc-unknown-simpleos"`.
   - Expected: fails closed with `SPL-PROVIDER-ABI-001` (`triple-mismatch`).
   - Present a matching `riscv64gc-unknown-simpleos` sidecar to `provider_gate` with `host_triple = "riscv64gc-unknown-simpleos"` -> admitted (`""`).

### REQ-HOST-DYN-SIMPLEOS-004 — SimpleOS SMF role-2 `dynload`, freestanding loader, baremetal spy drain, and plain-debug boundary

1. Inspect SimpleOS SMF role-2 dynamic-loading owners via `file_read`:
   - `src/app/gui_perf/simpleos_smf_dynload.spl`: `GuiSimpleOsSmfDynloadEvidence`, `gui_simpleos_smf_dynload_probe`
   - `src/os/kernel/loader/loader_api.spl`: `loader_dynopen_smf_library_bytes_for_arch`, `loader_dynsym`, `loader_dynsym_is_process_callable`, `loader_dynclose`
   - `src/os/smf/dynsmf_session.spl`: `DynSmfSession`, `dynsmf_default_manifest`
   - `src/app/startup/dynsmf_component_bridge.spl`: `dynsmf_component_catalog`, `dynsmf_component_startup_plan`
   - `src/compiler/70.backend/linker/smf_enums.spl`: `enum Platform:`, `enum Arch:`
2. Inspect `src/lib/nogc_sync_mut/sffi/guest_dlopen.spl` via `file_read`:
   - Expected: defines `struct DlopenResult:`, `pub fn guest_dlopen(path: text) -> DlopenResult:`, `pub fn guest_dlsym(...)`, and `pub fn guest_dlclose(...)`.
3. Inspect `src/lib/nogc_sync_mut/trace/bm_spy_drain_v1.spl` and `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl` via `file_read`:
   - Expected: `pub class BmSpyDrainV1:` with `me drain() -> Result<[TraceEventV1], TraceFailureV1>:` and `XraySpyV1` `me ingest(events: [TraceEventV1]) -> Result<i64, TraceFailureV1>:`.
4. Evaluate `trace_build_route_v1` on `riscv64gc-unknown-simpleos`:
   - Expected: `Dynamic` (LLVM) and `AlwaysOn` (Simple) fail closed with `Err(TraceFailureV1.UnsupportedTarget)` (SimpleOS runs plain debug `--profile=dev --debug --no-strip`, `xray=0`, until `bm_spy_emitter` compiler lowering lands), while `TraceInstrumentationV1.Off` succeeds with `TraceBuildRouteKindV1.Off`.
