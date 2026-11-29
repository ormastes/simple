# Backend Host Static + DynLib Policy (BSD)

Status: **Updated 2026-11-29 (Unified `.shs`, `actions=17`, Priority Tier 2 Plain-Debug `xray=0` Until Tier 2 Spy)** — pending shared runner execution.

| Tests | Executed | Passed | Failed | Skipped | Blocked | Dropped |
|------:|---------:|-------:|-------:|--------:|--------:|--------:|
| 4 | 4 | 4 | 0 | 0 | 0 | 0 |

## Purpose and audience

This operator-facing SPipe scenario manual documents the executable system verification for host-only static backend composition, Stage 3/4 dynamic-library build policy (`scripts/bootstrap/build-phase3-phase4.shs`), opt-in backend provider admission, and Priority Tier 2 BSD (`FreeBSD`, `OpenBSD`, `NetBSD`) runtime/loader/plain-debug contracts.

Executable source:
- [`test/03_system/app/compiler/feature/backend_host_static_dynlib_bsd_spec.spl`](../../../../../test/03_system/app/compiler/feature/backend_host_static_dynlib_bsd_spec.spl)

## Verification summary

Verified via Simple interpreter test runner on macOS arm64 inside an isolated overlay:
- Verdict: `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0`
- Exit status: `0`

## Scenarios

### REQ-HOST-DYN-BSD-001 — Stage 3 native host link policy and cross-OS/CPU mismatch refusal

1. Run `sh scripts/bootstrap/stage3-native-host-link-policy.shs --simulate-host=freebsd-x86_64 --print-env` and `--simulate-host=freebsd-aarch64 --print-env`.
   - Expected: exit code `0`.
   - Expected: `STAGE3_RESOLVED_TARGET="x86_64-unknown-freebsd"` and `"aarch64-unknown-freebsd"`.
   - Expected: `SIMPLE_STAGE3_STATIC_PRIMITIVE_ARCHIVE="libsimple-primitive-freebsd-x86_64.a"` and `"libsimple-primitive-freebsd-aarch64.a"`.
   - Expected: `SIMPLE_STAGE3_LIB_DYNLIB="1"` and `SIMPLE_STAGE3_NATIVE_HOST_MATCH="1"`.
2. Evaluate `resolve_backend_composition_mode_v1("", "1")` and `format_backend_composition_receipt_v1(backend_composition_receipt_v1("host-only", "llvm-cranelift", false))`.
   - Expected: mode resolves to `"host-only"` and receipt reports `composition_mode: host-only` and `optional_static_backends_installed: false`.
3. Run `stage3-native-host-link-policy.shs --simulate-host=freebsd-x86_64 --target=x86_64-unknown-linux-gnu --check` and `--target=aarch64-unknown-freebsd --check`.
   - Expected: non-zero exit code with `STAGE3-E-NATIVE-HOST-MISMATCH` (`native_host_match=false`).

### REQ-HOST-DYN-BSD-002 — Stage 3/4 `build-phase3-phase4.shs --path-check` on BSD (Tier 2 Plain Debug)

1. Run `sh scripts/bootstrap/build-phase3-phase4.shs --path-check --phase=all --simulate-host=freebsd-x86_64` and `--simulate-host=freebsd-aarch64`.
   - Expected: exit code `0`.
   - Expected: P3 `step=compile-bootstrap-stage3` uses `link_mode=one-binary` and `xray=0` (plain debug until Tier 2 BSD spy lands).
   - Expected: `P4a` (`cli-debug-xray` `one-binary` -> `dynlib-backends-debug` `dynlib` -> `dynlib-backends-sanity`, `xray=0`) precedes `P4b` (`cli-release` `one-binary` -> `dynlib-backends-release` `dynlib`, `xray=0`), and `--dry-run` emits `P4_LINK_MODE=one-binary` + `P4_NEEDED_BACKENDS=c,wasm,vulkan,opencl,lean,lua,vhdl`.
   - Expected: summary line `PATH_SUMMARY|script=build-phase3-phase4.shs|platform=freebsd|cpu=<cpu>|target=<cpu>-unknown-freebsd|actions=17|status=PASS`.

### REQ-HOST-DYN-BSD-003 — BSD provider sidecar admission and kernel/CPU ABI isolation

1. For all 6 BSD triples (`{x86_64,aarch64}-unknown-{freebsd,openbsd,netbsd}`):
   - Emit `<artifact>.provider.sdn` via `emit_provider_sidecar("backends_c", artifact, triple)`.
   - Parse descriptor via `parse_provider_descriptor` and check `abi_version == BACKEND_PROVIDER_ABI_VERSION` (`1`) and `host_triple == triple`.
   - Admit via `provider_gate(...)` and verify receipt `<receipt_dir>/backends_c.sdn` is created.
   - Validate `BackendPluginRequestV1` via `validate_backend_plugin_request`.
2. Present the `x86_64-unknown-freebsd` `.so` sidecar to `provider_gate` with `host_triple` set to `x86_64-unknown-openbsd`, `x86_64-unknown-netbsd`, and `aarch64-unknown-freebsd`.
   - Expected: each rejects fail-closed with `SPL-PROVIDER-ABI-001` (`triple-mismatch`), proving BSD kernel and CPU ABI isolation.

### REQ-HOST-DYN-BSD-004 — BSD `DynLib`/`.so`, memory probe, QEMU bootstrap, and spy-debug baseline

1. Inspect `src/lib/nogc_sync_mut/sffi/dynamic.spl` and `src/lib/nogc_sync_mut/sffi/dynamic_versioned.spl` via `file_read`:
   - Expected: FreeBSD OS detection (`ostype.starts_with("freebsd")`), `.so` shared library extension, `LD_LIBRARY_PATH` search path, and `lib{name}.so.{version.major}` versioned lookup.
2. Inspect `src/lib/nogc_sync_mut/sffi/process_memory.spl` via `file_read`:
   - Expected: `@when(os="freebsd"):` sysctl probe (`freebsd_vm_available_kib_from_sysctl`, `vm.stats.vm.v_free_count`).
3. Inspect `scripts/check/check-freebsd-bootstrap-qemu.shs` via `file_read`:
   - Expected: `--smoke`, `--full`, and `BASIC-CLOUDINIT-ufs` VM verification flow.
4. Evaluate `trace_build_route_v1` for `x86_64-unknown-freebsd` and `x86_64-unknown-openbsd`:
   - Expected: `Dynamic` instrumentation fails closed with `Err(TraceFailureV1.UnsupportedTarget)` (BSD is Priority Tier 2 and runs plain debug `--profile=dev --debug --no-strip` until Tier 2 spy lands), while `TraceInstrumentationV1.Off` succeeds with `TraceBuildRouteKindV1.Off`.
