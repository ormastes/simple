# Bug: candidate Vulkan sources report no real device enumeration data
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-08-11
**Status:** wait-verify (2026-12-08 ARM64 Linux audit: host fail-closed specs PASS — `venus_icd_fail_closed_spec.spl` 5/5, `vulkan_icd_virtio_bounds_spec.spl` 3/3, `vulkan_icd_virtio_spec.spl` 12/12, `bf10_virtio_capset_and_gpu_probe_spec.spl` 3/3, `gpu_vendor_probe_id_spec.spl` 4/4; `device_enumeration_boundary_spec.spl` 9/17 due to absent `vulkaninfo`/lavapipe ICD; gated on QEMU VirtIO-GPU Venus / SimpleOS PCI board verification)
**Boundary:** `vulkan.device.enumeration@1` (lane L2 of the board Vulkan
counterpart effort)
**Files:**
- `src/lib/nogc_async_mut/gpu/vulkan_icd_virtio.spl:52-59` (`_venus_transport_send`)
- `src/os/drivers/gpu/gpu_vendor_probe.spl:143-153` (`QualcommArmGpuProbe.probe()`, and
  the identically-shaped `CudaGpuProbe`/`AmdGpuProbe`/`IntelGpuProbe`/`RiscvSoftGpuProbe`
  constructors)

## What was checked

Both candidate files were read in full to see whether Simple reports anything
real for physical-device enumeration (device name/vendor/device id/API
version, queue families, memory heaps/types, limits).

- `vulkan_icd_virtio.spl`: the module docstring (line 1-9) already says the
  transport is "modeled ... pending virtio-gpu kernel driver integration".
  `_venus_transport_send` (line 52-59) always returns
  `VenusCallResult(is_ok: true, error: "", handle: _venus_handle_ctr, payload_size: 0)`
  where `_venus_handle_ctr` is a local incrementing counter — a fabricated
  handle, not data read from any device. There is no function anywhere in the
  183-line file that reads or reports a device name, a queue family, or a
  memory heap/type.
- `gpu_vendor_probe.spl`: every one of the five vendor probes
  (`CudaGpuProbe`, `AmdGpuProbe`, `IntelGpuProbe`, `QualcommArmGpuProbe`,
  `RiscvSoftGpuProbe`) hard-codes `device_id: 0` in its `.probe()`
  constructor, and each class's own `is_available()` is defined as
  `self.device_id > 0` — so every probe self-reports unavailable by
  construction. The module docstring (line 5-7) confirms this is intentional:
  "Each probe returns an 'unavailable' descriptor by default; hardware-specific
  layers fill real values when the device is detected" — but no such
  hardware-specific layer exists yet.

## Verdict

Neither file reports anything real at the `vulkan.device.enumeration@1`
boundary today. This is a STUB, confirmed by reading, not assumed.

## Unblock condition

Either file starts reporting real enumeration data once (a) virtio-gpu ring
I/O is wired to `_venus_transport_send` and the Venus `VK_STRUCTURE_TYPE_*`
device/queue/memory query responses are decoded, or (b) a vendor probe is
backed by a real ICD/DRM query (e.g. reading `vkEnumeratePhysicalDevices`
output for a bound Vulkan loader) instead of a hard-coded `device_id: 0`. At
that point `candidate_enumeration_is_available()` in
`src/os/drivers/gpu/board_vulkan/boundary_enumeration_provider.spl` should
flip and a real `DeviceEnumerationRecord` should be produced from the
candidate's actual data instead of `ProviderStatus.unavailable`.

## Disposition for this lane (L2)

The `vulkan.device.enumeration@1` boundary, schema, comparison relation and
Mesa-lavapipe counterpart fixture were still built in full
(`src/os/drivers/gpu/board_vulkan/boundary_enumeration_model.spl`,
`boundary_enumeration_provider.spl`,
`test/01_unit/os/vulkan/device_enumeration_boundary_spec.spl`). The candidate
side honestly reports `ProviderStatus.unavailable` rather than a fabricated
passing record — the spec proves the framework correctly refuses to treat
`unavailable` as a pass, per `.claude/rules/board-runnable.md` and the
counterpart plan's "unavailable is never a pass" rule.

## Status update (lane H1, 2026-08-11): `vulkan_icd_virtio.spl` half FIXED (fail-closed)

`_venus_transport_send` no longer fabricates success. It now returns
`Result<VenusCallResult, VenusTransportError>`, where `VenusTransportError`
is `Unavailable(text)` or `Failed(text)` — a real, honest device-availability
check (`_venus_device_available`, currently and correctly always `false`,
since no real virtio-gpu transport is wired up) gates the only path that used
to hand out an incrementing counter as a "handle". `VenusCallResult` gained a
typed `status: VenusCallStatus` field (`Ok`/`Unavailable`/`Failed`) so a
caller cannot mistake "unavailable" for "success" by checking only the
`is_ok` boolean, and so a genuine future device-side error (`Failed`) will
not be misread as "device not present" (`Unavailable`) or vice versa.

Every public `venus_icd_*` entry point (`create_instance`, `create_device`,
`allocate_memory`, `create_buffer`, `destroy_instance`) now reports the typed
unavailable/failed status instead of `is_ok: true`, and issues no handle when
unavailable. `soc_profile.spl` was not touched — this does not make venus
work, it makes it stop lying about working.

Caller impact: `boundary_enumeration_provider.spl`'s
`_venus_transport_reports_device_payload()` already only trusted
`device.is_ok and device.payload_size > 0`, which was always false anyway
(payload_size was always 0), so `candidate_enumeration_is_available()`'s
verdict is unchanged — this fix closes a fail-open hole in the ICD itself
without altering that caller's already-correct conclusion.

Proof: `test/01_unit/os/vulkan/venus_icd_fail_closed_spec.spl` (5 examples,
all pass against the fixed code; sabotage-reintroducing the always-true
`_venus_device_available` body turned 3 of 5 RED, naming the fabricated
success — `assert_equal failed: expected 0, got 4` on the handle-issuance
check — before the fix was restored). The two pre-existing specs
(`test/01_unit/` and `test/unit/` duplicate trees,
`lib/nogc_async_mut/gpu/vulkan_icd_virtio_spec.spl`) were updated to assert
the new honest behaviour instead of the old fabricated-success behaviour
(12 examples each, all pass); `device_enumeration_boundary_spec.spl` needed
no changes (17 examples, all still pass).

**Still open:** `gpu_vendor_probe.spl`'s five vendor probes (owned by a
different lane, H3/probe-adapter) were not touched here — see that lane's
scope. A real virtio-gpu transport (ring buffer I/O, Venus
`VK_STRUCTURE_TYPE_*` decode) still does not exist; `_venus_device_available`
is the single wire-in point for when it does.


## 2026-11-25 triage (release/1.0.0, worktree p2w6-al) — fixed half persists; open half is hardware-lane

Verified by code inspection at release/1.0.0 HEAD (`f3fb8f24dc9`):

- **Fixed half (H1, fail-closed) is intact.**
  `src/lib/nogc_async_mut/gpu/vulkan_icd_virtio.spl` still has
  `VenusTransportError` (`:69`), `VenusCallStatus` (`:57`),
  `_venus_device_available` (`:445`), and `_venus_transport_send` (`:451`)
  returning `Err(VenusTransportError.Unavailable(...))` with no fabricated
  handle; every public `venus_icd_*` entry point maps the typed status
  through `_venus_result_from_transport` (`:465`). No regression to the old
  always-`is_ok: true` counter-handle behavior.
- **Open half is genuinely still open.** All five vendor probes in
  `src/os/drivers/gpu/gpu_vendor_probe.spl` still hard-code `device_id: 0`
  (`:45,89,132,176,...`) with `is_available()` defined as
  `self.device_id > 0`. Closing this half needs a real ICD/DRM query —
  hardware/owner-lane work, not a bounded pure-Simple fix.

Execution limit: `test/01_unit/os/vulkan/venus_icd_fail_closed_spec.spl`
exists but could not be re-run on this host — `bin/simple.exe test` fails
repo-wide at this HEAD (pinned seed rejects `@representation_boundary` in
the test runner). Status stays **open** for the `gpu_vendor_probe.spl` half
only; no header change.

## 2026-11-26 triage on a real-GPU Linux host (gpuvk lane, aarch64 NVIDIA GB10) — stays OPEN, gap narrowed

Seed `/home/yoon/.cache/cargo-target-wr-seed1126b/release/simple` (sha256 prefix
`fb80903917d6d5f5`), worktree on release/1.0.0 `add1f502e86`.

This record's earlier text is stale in two places:

- `gpu_vendor_probe.spl` no longer derives availability from `device_id > 0`. A
  `GpuProbeState` enum (`NotProbed` / `NoDevice` / `DevicePresent(id)`) was added, and every
  vendor `.probe()` returns `NotProbed`.
- A real host vendor probe now exists in the userland library:
  `gpu_vendor_probe_sysfs` / `gpu_vendor_probe_host`
  (`src/lib/nogc_async_mut/gpu/vulkan_icd_virtio.spl`) read sysfs DRM PCI ids and the matching
  ICD manifest.

The specs could not run on the earlier Windows lanes. They now run green here:
`venus_icd_fail_closed_spec` 5/5, `gpu_vendor_probe_id_spec` 4/4,
`device_enumeration_boundary_spec` 17/17, `vulkan_icd_virtio_spec` 12/12.

Live probe on this host (`SIMPLE_EXECUTION_MODE=interpret seed run`):

```
host avail=true vendor=nvidia vid=4318 did=11794 card=card0 icd=/usr/share/vulkan/icd.d/nvidia_icd.json reason=sysfs-pci-device-detected
venus avail=false reason=no-virtio-gpu-sysfs-device
candidate_enumeration_is_available=false
```

So the Linux host probe reports real data (`10de:2e12`, matching `/sys/class/drm/card0`), and the
Venus side correctly fails closed on a host with no virtio-gpu.

**Remaining gap (why this stays OPEN):** `vulkan.device.enumeration@1` needs queue families,
memory heaps/types and limits. A PCI vendor/device id is not that data. The SimpleOS-side
candidate (`src/os/drivers/gpu/gpu_vendor_probe.spl`, read by
`boundary_enumeration_provider.spl`'s `_vendor_probe_reports_any_device`) still has no
kernel-side source. Wiring the Linux sysfs probe into those kernel driver probes would be wrong
twice over: it is not available on the board, and `candidate_enumeration_is_available()` would
flip to `executed` on id-only data. Closing this needs one of two things:

- (a) a SimpleOS PCI-scan (`src/os/drivers/pci/`) to vendor-probe bridge that yields
  `DevicePresent`, **together with** a provider change so that an id alone does not count as
  enumeration;
- (b) a real virtio-gpu Venus transport that decodes the device, queue and memory replies.

Both are board/driver-lane work and need board evidence under `.claude/rules/board-runnable.md`.
No code change in this lane.

## BF-10 Addendum (2026-11-26, status stays OPEN)

- **Code hardening (`src/os/drivers/gpu/`):**
  - Added `GpuVendorRegistry.not_probed_count()`, `no_device_count()`, `all_probes_unrun()`, and explicit `not_probed=<n> no_device=<n>` reporting in `src/os/drivers/gpu/gpu_vendor_probe.spl` so unrun `NotProbed` stubs remain visibly distinguishable from real probed `NoDevice` states.
  - Replaced raw `shell(_lavapipe_vulkaninfo_command())` with `process_run_bounded("/usr/bin/env", ["VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json", "vulkaninfo"], LAVAPIPE_ENUMERATION_TIMEOUT_MS, LAVAPIPE_ENUMERATION_MAX_OUTPUT_BYTES)` in `src/os/drivers/gpu/board_vulkan/boundary_enumeration_provider.spl`.
- **Host verification (`SIMPLE_LIB=src`, `--mode=interpreter`):**
  - `test/01_unit/os/wm_bf10/bf10_virtio_capset_and_gpu_probe_spec.spl` (plus `venus_icd_fail_closed_spec.spl` and `readback_boundary_gate_spec.spl`).
- **Remaining open gap:** Matches upstream 2026-11-26 triage above — SimpleOS candidate still needs queue families, memory heaps/types, and limits via board PCI/Venus transport (`status=open` preserved).

## 2026-11-27 W5-3 Precondition Hardening & Host Verification (`fix-implemented-verification-pending`)

- **Source (`src/lib/nogc_async_mut/gpu/vulkan_icd_virtio.spl`)**:
  - Confirmed real sysfs/DRM/ICD probing (`venus_probe_sysfs_drm`, `gpu_vendor_probe_sysfs`, `gpu_vendor_probe_host`, `venus_icd_probe_host`) and fail-closed `_venus_device_available()` / `_venus_transport_send()`.
  - Hardened `venus_icd_connect` (`ring_size <= 0` -> `false`), `venus_icd_allocate_memory` (`size <= 0` -> `VenusCallStatus.Failed`, `"invalid-allocation-size"`), and `venus_icd_create_buffer` (`size <= 0` -> `VenusCallStatus.Failed`, `"invalid-buffer-size"`).
- **Host verification (`SIMPLE_LIB=src`, `--mode=interpreter` on Windows)**:
  - `test/01_unit/lib/nogc_async_mut/gpu/vulkan_icd_virtio_bounds_spec.spl` (new): 3/3 PASS.
  - `test/01_unit/lib/nogc_async_mut/gpu/vulkan_icd_virtio_spec.spl`: 12/12 PASS.
  - `test/01_unit/lib/gpu/vulkan_icd_virtio_probe_spec.spl`: 5/5 PASS.
  - `test/01_unit/os/vulkan/venus_icd_fail_closed_spec.spl`: 5/5 PASS.
  - `test/01_unit/lib/gpu/gpu_vendor_probe_id_spec.spl`: 4/4 PASS.
  - `test/01_unit/os/wm_bf10/bf10_virtio_capset_and_gpu_probe_spec.spl`: 3/3 PASS.
  - (`device_enumeration_boundary_spec.spl`: 9/17 PASS on Windows — 8/17 fail solely on Linux `vulkaninfo`/lavapipe ICD subprocess absence.)
- **Pending**: QEMU VirtIO-GPU Venus / SimpleOS PCI board verification (`waiting-for: QEMU VirtIO-GPU Venus / SimpleOS PCI board verification`).

## Verification Update (2026-12-18, qsw-q2, wsl_ubuntu_p2_x86_64, CODE_SHA=c6bb3c78b09936b3e4fcf9caac8da43a3f7274e6)

- **Status:** `verification_pending` (held — no live Vulkan ICD/GPU device enumeration environment or bootable SimpleOS QEMU image in WSL `ubuntu-p2`).
- **Live check:** `check-simpleos-x86-64-wm-qemu-readiness.shs` -> `not-ready` (`reason: grub-mkstandalone not found`); `vulkaninfo` absent in WSL `ubuntu-p2`.
- **Closure Gate:** Live VirtIO-GPU / Vulkan ICD hardware or QEMU device-enumeration verification and `close_evidence` (`reproducer`/`prevention`) `_spec.spl` pair remain incomplete; kept `verification_pending`.
