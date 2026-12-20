# Simple Host Access through SoSIX and HAL — Executable Specification Manual

Generated from [host_access_sosix_hal_spec.spl](../../../../../../test/03_system/app/lint/feature/host_access_sosix_hal_spec.spl).
Architecture: [host_access_sosix_hal.md](../../../../../04_architecture/runtime/rt_api/host_access_sosix_hal.md).

## Covered Requirements

| Requirement | Rule / Mechanism | Summary |
|---|---|---|
| `REQ-HOST-ACCESS-001` | `HOST-ACCESS-001` | Portable code routes host OS calls through SoSIX; direct `rt_file_*` / `open` / aliases fail while canonical SoSIX providers and pure local `rt_example` functions pass. |
| `REQ-HOST-ACCESS-002` | `HOST-ACCESS-002` | Hardware/MMIO/port/inline-asm primitives route through HAL providers; portable direct calls and `asm!` fail. |
| `REQ-HOST-ACCESS-003` | `HOST-ACCESS-003` | Unclassified foreign symbols, unbounded dynamic lookups/function pointers, and opaque archives are reported as `Unresolved` / `Incomplete` rather than silently approved. |
| `REQ-HOST-ACCESS-004` | `HOST-ACCESS-004` | `@host_access("<id>")` tags validate against `config/policy/host_access_policy.sdn`; copied or misplaced tags confer zero authority. |
| `REQ-HOST-ACCESS-005` | `HOST-ACCESS-005` | Execution domain (`build_host`, `target_runtime`, `guest`) and target triple must match the active grant. |
| `REQ-HOST-ACCESS-006` | `HOST-ACCESS-006` | Startup phase and `permitted_entry` are checked both locally and in the analytic transition verifier (no pure-plan I/O, no post-handoff early map, no prefetch execution). |
| `REQ-HOST-ACCESS-007` | `HOST-ACCESS-007` | Temporary migration waivers enforce explicit `expires_on` bounds and reject expired usage. |
| `REQ-HOST-ACCESS-008` | `HOST-ACCESS-008` | Public portable APIs must not expose raw handle or MMIO pointer types (`RawFd`, `RawHandle`, `MmioPtr`, `UnsafeRawPtr`, `LibcHandle`). |

## Representative Vertical Slice Scenarios

1. **Portable caller rejection + safe fix:** Importing `rt_file_open as open_raw` in `src/app/cfg/loader.spl` emits `HOST-ACCESS-001` pointing to resolved `rt_file_open` with safe replacement `sosix_posix_open`.
2. **Canonical SoSIX provider:** `src/lib/nogc_async_mut/sosix/posix.spl` passes under `sosix.posix.file_ops`.
3. **Early loader mapping:** `src/compiler/99.loader/smf_mmap_native.spl` with `@host_access("startup.linux.map_image")` passes only in `target_runtime`, `x86_64-linux-gnu`, `pre_runtime`, `native_image_entry`.
4. **Analytic ABI & ratchet diff:** PE/Mach-O/ELF/WASM symbols normalize to canonical names, cache keys mutate on any input change, and PR fingerprint diffs fail on any newly introduced violation regardless of deletions elsewhere.
5. **Reviewed SoSIX and HAL owner grants:** Loading `config/policy/host_access_policy.sdn` via `parse_host_access_policy_sdn` approves each registered provider (`sosix.io.process_ops`, `sosix.io.env_ops`, `sosix.io_runtime`, `hal.os.mmio_hardware`, `hal.x86.port_io`) on its exact owning module and permitted entry while rejecting neighboring non-provider paths (`HOST-ACCESS-001` for SoSIX, `HOST-ACCESS-002` for HAL).
