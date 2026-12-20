# Guest VFS Reboot Persistence, Boot Validation & Update Rollback Specification

- **Source spec:** `test/03_system/app/guest_vfs_reboot_persistence_spec.spl`
- **Status:** Executable SPipe manual (`0` stubs)

## Covered Scenarios
1. **OS-01 (Boot Manifest, User ELF64 Validation & 10-Boot Lifecycle):** Rejects direct-kernel/seed substitutes and `0x100000` multiboot ELF entry addresses; accepts valid `ET_EXEC`/`EM_X86_64` user ELF64 images with `PT_LOAD` and `PT_TLS`; records 10 consecutive monotonic cold boots, orderly reboot, and clean reaping of 2 independent user processes.
2. **OS-03 (Never-Half-Initialized Staged Mount):** Verifies failed probes (missing disk, missing font store) remain unpublished (`MOUNT_RECOVERABLE_ERROR`) with `0` fault loops until all prerequisites succeed.
3. **OS-03 (Atomic Profile Persistence & Negative Errors):** Exercises create directory, atomic `.tmp.<gen>` write + rename, power-loss recovery after reboot preserving committed bytes, explicit `ENOSPC` / `EROFS` refusals without false saved confirmation, and deletion.
4. **SYS-01 (Transactional A/B Rollback):** Exercises interrupted A/B update automatic rollback to `slot_a`, service restart supervision, config schema verification, diagnostic bundle generation, and subsequent clean commit to `slot_b`.
