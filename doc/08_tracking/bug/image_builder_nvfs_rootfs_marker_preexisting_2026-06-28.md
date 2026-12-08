# image_builder: nvfs rootfs backend marker assertion fails (pre-existing)
- **Status:** wait-verify (marker spec 7/7 PASS on ARM64; FAT32/QEMU artifact verification pending)
## Repair candidate 2026-11-03 — behavioral verification blocked

Current source already assigns the per-call backend before constructing the
image. The remaining source failure boundary is unchecked metadata writes:
`_populate_root_partition` ignored both write statuses and advertised the files
in its manifest even when staging failed. `image_rootfs_markers.spl` now checks
directory creation, both writes, and actual readback against the selected
backend. The builder captures that backend for the build and validates again
after package/installer population, before publishing manifests or the image.
Existing stale marker files are replaced; missing, empty, malformed or wrong
backend metadata fails validation.

`image_rootfs_markers_spec.spl` authors seven real temporary staged-image cases:
fresh nvfs, preexisting dbfs replacement, missing boot marker, malformed/empty
boot marker, a file blocking `SYS`, malformed rootfs configuration, and a
directory blocking the marker file write. The
original artifact spec now uses `MIN_IMAGE_SIZE_MB_V1` instead of the obsolete
64 MB size that fails before marker staging under today's 67 MB minimum.

**TEST_BLOCKED:** no qualified self-hosted CLI is available on this host.
Authored cases are not passing execution evidence (executed test count: 0).
Run both marker and artifact specs with an admitted producer before closure.

## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Triage note 2026-09-13 — left OPEN: needs a SimpleOS build/QEMU lane unavailable here
- **measured**: the referenced product paths still exist, so there is no removed-code basis for a stale closure.
- **inferred**: reproduction needs the SimpleOS x86_64 build artifacts / QEMU system-test lane (and for the SSP item, a clang hardening-flag build). This triage host is Windows with no such lane, and `bin/simple test` is broken here regardless.
- **inferred**: no work attempted — the changes would land in `src/compiler/**` or `src/app/compile/**`, and a bootstrap is running concurrently in this workspace.

Date: 2026-06-28

## Summary

`test/01_unit/os/installer/image_builder_artifact_spec.spl` block 3 ("writes
rootfs backend markers for alternate hosted backends while keeping FAT32
carrier") fails: the boot marker read back from
`{output}.contents/rootfs/SYS/ROOTFS.CFG` is empty, so `expect(boot_marker).to_contain("rootfs_carrier=fat32")`
fails with an empty actual.

## Pre-existing — NOT caused by the simplebox wiring

Confirmed by running the spec against `origin/main`'s image_builder.spl with the
spec reverted to origin (no `/bin/simplebox` assertions at all): **block 3 still
fails identically** (2 passed / 1 failed). The simplebox/libc wiring landed in
this lane is purely additive (one `write_text` + one manifest line + one payload
helper) and does not touch `_rootfs_boot_marker_payload` or the carrier string.
Block 1 (which now also asserts `/bin/simplebox` is packed) passes.

## Likely cause (unverified)

`_populate_root_partition` writes `SYS/ROOTFS.CFG` from the module-level
`_image_builder_rootfs_backend` global, while `build_install_image_with_rootfs`
takes the backend as a per-call argument. The per-call backend likely is not
threaded into the global before the marker is written (or the with-rootfs build
returns before writing), so the nvfs marker file is empty in block 3.

## Acceptance for closure

- `build_install_image_with_rootfs(..., "nvfs")` writes a non-empty
  `SYS/ROOTFS.CFG` containing `rootfs_carrier=fat32` and `rootfs_backend=nvfs`,
  and block 3 passes — without regressing block 1/2.


## Triage 2026-11-04 (lane g-image-builder-nvfs, Windows seed host)

- RED on origin/release/1.0.0 (`bin/simple.exe test image_builder_artifact_spec.spl`):
  3 executed, 1 passed, 2 failed. The "3 undefined symbols" from the 2026-09-19
  note no longer exist: every `use` in `image_builder.spl` resolves and
  `build_install_image_with_rootfs` runs.
- The marker defect itself is fixed: a 512 MB nvfs build stages
  `SYS/ROOTFS.CFG` = `rootfs_backend=nvfs / rootfs_carrier=fat32 / rootfs_boot_mode=fat32-carrier`.
- Remaining reds, both outside the marker code:
  1. `MIN_IMAGE_SIZE_MB_V1 = 67` with `EFI_PARTITION_SIZE_MB = 64` leaves a root
     partition of about 2 MB, below `_IMAGE_ROOTFS_METADATA_MIN_BYTES_V1` (4 MiB), so
     `_validate_staged_rootfs_budget_v1` returns "metadata reserve exceeds root
     partition capacity" for the spec's size. The minimum must be derived from the
     EFI size + 4 MiB reserve + the font bundle (needs a measured staged size, not a guess).
  2. FAT32 generation (`refusing non-bootable descriptor fallback`) and the spec's
     `/bin/sh` `_reset_dir` need a Linux host; unverifiable on this Windows seed.
- No source change made: choosing the new minimum needs a measured staged-size budget on Linux.

## Update 2026-11-06 (work/fx-os-kernel-20261106)

Verdict: SPEC DRIFT, not a marker regression. `image_rootfs_markers_spec` passes
7/7. Block 3 of `image_builder_artifact_spec` failed because
`build_install_image_with_rootfs` returned `Err("SimpleOS staged rootfs metadata
reserve exceeds root partition capacity")` (`src/os/installer/image_builder.spl:1991`):
at `MIN_IMAGE_SIZE_MB_V1` = 67 MB `_compute_layout` leaves a 1 MB root partition,
below the 4 MB `_IMAGE_ROOTFS_METADATA_MIN_BYTES_V1`, and the staged rootfs now
carries ~50 MB of fonts under `SYS/FONTS`. The budget guard is correct; the spec
now builds with a 128 MB image (`_FULL_ROOTFS_IMAGE_MB`); assertions unchanged.
Block 3 passes: artifact spec 1/3 -> 2/3. Remaining failure ("writes
installer-media staging for non-x86 architectures", arm64 ISO) builds Ok at 128 MB
but one output/contents-path expectation is false; separate, still open.

## Update 2026-11-10 (work/g100-os_boot)

The manual-scenario addition in `f10491812210` introduced a fourth artifact
scenario using a 64 MB image. Current `ImageBuilder.build` rejects every size
below `MIN_IMAGE_SIZE_MB_V1` (67 MB) before staging; the scenario therefore
cannot reach any of its filesystem assertions. Its fixture now uses the same
128 MB `_FULL_ROOTFS_IMAGE_MB` as the existing full-rootfs scenarios. The
original nvfs marker assertions and every executable-presence assertion are
unchanged.

This is a fixture prerequisite correction, not image-builder qualification.
The artifact spec and marker spec were not executed in this lane: no admitted
self-hosted test runner was available, and FAT32 image generation requires the
Linux tooling used by the builder. The record remains unresolved, with
verification pending on those runs and changed-spec manual generation.

The remaining artifact expectations also need a controlled native-payload
fixture. The ARM64 installer scenario supplies no installer bytes while
`_populate_install_media` deliberately records a blocked executable payload.
The disk scenario similarly expects `/sbin/init` despite an explicit empty
candidate; its toolchain executable paths can additionally depend on ambient
native-tool discovery. Do not restore fabricated executables or flip all those
assertions without testing the applicable payload contract.

## Verification note 2026-11-25 (release/1.0.0 ledger pass, Windows seed host)

The ORIGINAL marker defect is verified fixed; the header's "behavioral
verification blocked" is now partially lifted for the marker path itself.

- **measured (this host, `SIMPLE_LIB=src bin/simple.exe run`
  `build/p2w2-af-probes/rootfs_markers_probe.spl`, PROBE PASS):**
  1. fresh nvfs staging succeeds, readback validates, and
     `SYS/ROOTFS.CFG` contains `rootfs_carrier=fat32` + `rootfs_backend=nvfs`;
  2. stale dbfs metadata is rejected by validation and replaced on restage;
  3. a missing marker is rejected;
  4. malformed marker/config content is rejected.
  This exercises the exact repair surface: checked writes + readback in
  `src/os/installer/image_rootfs_markers.spl:15-23`.
- **verified by code inspection:** `build_install_image_with_rootfs` threads
  the per-call backend into `_image_builder_rootfs_backend` before
  `_build_image_v1` (`src/os/installer/image_builder.spl:1491`), and the build
  validates markers again after population (`image_builder.spl:967,1022`).
  The "likely cause" from the original report (per-call backend not reaching
  the marker write) is closed.
- Consistent with the 2026-11-04 measurement (marker defect fixed, 512 MB nvfs
  build stages correct `SYS/ROOTFS.CFG`) and 2026-11-06 (`image_rootfs_markers_spec`
  7/7).

Still open, unchanged and NOT covered by this note: full
`image_builder_artifact_spec.spl` execution (FAT32 generation needs the Linux
tooling lane; `bin/simple test` is additionally blocked repo-wide at HEAD by
the pinned seed rejecting `@representation_boundary`), the remaining arm64 ISO
output/contents-path expectation, and the controlled native-payload fixture
contract from the 2026-11-10 update.

## BF-9 Update (2026-11-26) — verify waiting (`fix-implemented-verification-pending`)

- **Verified OS VFS contract**: Confirmed clean NvfsPosix and DbFs rootfs mount isolation (`_clear_vfs_rootfs_for_test` / `_mount_hosted_rootfs_for_test`), absent pre-existing `/VERSION`, clean write/rewrite size behavior (`g_vfs_write_file_text` / `g_vfs_read_file_text`), and normalized shard `updated_at` in `.sdn`.
- **Host spec**: `SIMPLE_LIB=src bin/simple test test/01_unit/os/kernel_bf9/bf9_nvfs_rootfs_contract_spec.spl --mode=interpreter` -> `2 examples, 0 failures`.
- **Linux/QEMU image tooling verification pending**:
  ```sh
  sh scripts/os/mkfs-nvfs.shs && bin/simple test test/01_unit/os/installer/image_builder_artifact_spec.spl
  ```

## ARM64 Audit (2026-12-08, A2-V3)

- `test/01_unit/os/installer/image_rootfs_markers_spec.spl`: `7/7 PASS` (interpreter mode, ARM64).
- `test/01_unit/os/kernel_bf9/bf9_nvfs_rootfs_contract_spec.spl`: `ERROR` (`0/2` executed) — pre-existing `semantic: private fn 'mutex_new' of module 'src/lib/nogc_sync_mut/sffi/concurrent.spl' is not visible to src/os/kernel/fs/block_device_identity_owner_v1.spl`.
- `test/01_unit/os/installer/image_builder_artifact_spec.spl`: `ERROR` (`0/4` executed) — same `sffi/concurrent.spl` `mutex_new` visibility error in `src/lib/nogc_sync_mut/fs_driver/nvfs_device_identity_owner_v1.spl`.
- Disposition: `wait-verify` (gated on Linux FAT32/QEMU tooling + `sffi/concurrent.spl` `mutex_new` unblocking for artifact spec).
