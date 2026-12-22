# A torn first FAT32 journal header stops the volume from mounting

**Status:** fixed 2026-12-22 (see Resolution). Found 2026-12-22 by the ARM64 power-cut matrix (TODO 1580).

**Owner:** SimpleOS FAT32 filesystem owner.

If power fails while the first journal header is being written, the volume no
longer mounts, although `/SERVER.DB` and the namespace are still intact.

## Reproduce

Run `scripts/check/check-simpleos-arm64-fat32-replace-powercut.shs`. State
`replace-009` has both payload sectors (LBA 17 and 18) in full, the first 128
bytes of the header at LBA 16, and bank 1 (LBA 24) still zero. The guest prints
`[far] fail mount`. The other 138 states recovered in that run. A repeat on a busy
disk failed six more (`replace-038` to `replace-043`), which passed when rerun
alone; a slow host flush makes the driver time out.

## Cause

`fat32_atomic_replace_recover_device` accepts a journal when both headers are
zero, or when at least one is valid. Here one is zero and one is invalid, so
`fat32_replace_choose_bank` returns `Invalid` and mount fails closed.

`doc/04_architecture/os/fat32_atomic_replace_recovery.md` says no sector-write
atomicity is assumed, and that recovery uses the other bank after a torn write.
Before the first commit there is no other valid bank. The FAR-003 unit specs cover
one valid bank and two invalid banks, but not one invalid and one zero bank.

## Resolution

The project owner approved provisioning a valid empty journal. The image builders
and the first mount of a volume with a blank journal write a DONE record
(generation 0, no images) to bank 1. The first replacement writes bank 0, so a
torn header there falls back to bank 1. A setup write that was cut short is
completed by the next mount. The upstream change is simple-os #73.

Accepting one zero and one invalid bank as blank was rejected. A COMMITTED header
in bank 0 that is damaged after its images were partly written looks the same.
A new volume accepts that risk for media damage to the first record, as every
later replacement already did; power loss alone cannot cause it. An unreadable
payload sector still refuses to mount.
FAR-003 still requires two invalid banks to fail closed.

**Remaining limit:** an older volume that is already in the torn state still
refuses to mount, because it cannot be told apart from that damage.

**Evidence:** `check-simpleos-arm64-fat32-replace-powercut.shs` passed 141 of 141
states on ARM64 QEMU. Two states are new and cover the setup write. QEMU
`-kernel` boot is not real-firmware or board evidence. Interpreter tests:
`fat32_atomic_replace_transaction_spec.spl`, "journal before the first
replacement".
