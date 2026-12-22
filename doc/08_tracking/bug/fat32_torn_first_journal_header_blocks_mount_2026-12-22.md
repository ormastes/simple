# A torn first FAT32 journal header stops the volume from mounting

**Status:** open. Found 2026-12-22 by the ARM64 power-cut matrix (TODO 1580).

**Owner:** SimpleOS FAT32 filesystem owner. This is a recovery-protocol decision.

If power fails while the first journal header is being written, the volume no
longer mounts, although `/SERVER.DB` and the namespace are still intact.

## Reproduce

Run `scripts/check/check-simpleos-arm64-fat32-replace-powercut.shs`. State
`replace-009` has both payload sectors (LBA 17 and 18) in full, the first 128
bytes of the header at LBA 16, and bank 1 (LBA 24) still zero. The guest prints
`[far] fail mount`. The other 138 of 139 states recover.

## Cause

`fat32_atomic_replace_recover_device` accepts a journal when both headers are
zero, or when at least one is valid. Here one is zero and one is invalid, so
`fat32_replace_choose_bank` returns `Invalid` and mount fails closed.

`doc/04_architecture/os/fat32_atomic_replace_recovery.md` says no sector-write
atomicity is assumed, and that recovery uses the other bank after a torn write.
Before the first commit there is no other valid bank. The unit specs corrupt a
bank only when the other one is valid, so they do not cover this state.

## Fix options

- Provision the journal with a valid DONE record in bank 1. The first commit
  then has a bank to fall back to. Existing zero-filled journals need a
  migration.
- Treat "one zero bank, one invalid bank" as pristine. This is riskier: a
  COMMITTED header in bank 0 that is damaged after its directory images were
  partly written looks the same, and mounting would then expose a mixed
  directory.

The matrix passes when `replace-009` reads the OLD disk.
