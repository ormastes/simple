# Local Research — QEMU, SimpleOS, RV64/RV32, BSD & Multi-Platform Resolution (`release/1.0.0`)

**Date:** 2026-12-15 (KST)  
**Baseline:** `origin/release/1.0.0` @ `0c3f0bba993f420374df6da4b365abd121a4f8f3`

## 1. Audited Codebase & Script Findings Across Plan Sub-Lanes

| Sub-Lane | Audited Paths | Empirical State at `0c3f0bba993f` |
|---|---|---|
| **ARM64 EL0 Handoff (`comment_cheat_absent_capabilities_2026-08-10`, `todo:1312`)** | `src/os/kernel/arch/arm64/user_entry.spl`, `examples/09_embedded/simple_os/arch/arm64/boot/{crt0.S,baremetal_stubs.c}`, `test/01_unit/os/kernel/arch/arm64_user_exit_return_contract_spec.spl` | `user_entry.spl:80` retains `# ponytail:` deferral; `baremetal_stubs.c:7012` uses 3 single-slot globals; `crt0.S` lacks `arm64_enter_user_virtual` / `arm64_user_exit_resume` 128-byte nested frame; contract spec fails 9/13. |
| **Freestanding `crt0` & EFI Boot (`baremetal_i686_no_real_firmware_boot_lane_2026-11-16`, `todo:1187`)** | `src/lib/nogc_async_mut_noalloc/baremetal/freestanding/crt0_*.S`, `examples/09_embedded/simpleos_nvme_fw/fw_xc/main.spl`, `scripts/check/check-baremetal-efi-boot.shs` | `fw_xc/main.spl` calls `rt_mmio_write8(0, ch)` for console UART, missing from `freestanding/crt0_*.S`; harness checks `lld-link` even under `--linker simple` and hardcodes `EXPECT`. `OVMF32` missing on `thor`. |
| **RV64 / RV32 NVMe Firmware & SOSIX Matrix** | `examples/09_embedded/simpleos_nvme_fw/fw_rv32/{build,boot}.shs`, `fw_rv64/{build,boot}.shs`, `src/os/kernel/arch/riscv32/linker.ld`, `src/os/kernel/loader/riscv64_authenticated_media_policy.spl`, `examples/09_embedded/simple_os/arch/riscv64/smoke_entry.spl` | Both `fw_rv32` and `fw_rv64` have `.nandram` linker sections and self-hosted `bin/simple` LLVM support via `require-self-hosted.shs`. `smoke_entry.spl:99` calls `rv64_legacy_fs_exec_disabled_v1()` missing definition, breaking `sosix_qemu_remaining_owners_spec.spl` (3/4). |
| **A9 Internal Linker (`todo:1190`)** | `doc/08_tracking/bug/boot_layout_a9_board_blocked_2026-09-19.md`, `scripts/os/build-simpleos-aarch64-{limine-kernel,efi-esp}.shs`, `scripts/check/check-simpleos-arm64-efi-real-firmware-boot.shs` | `A9` refers to internal linker Lane A9 (`elf_boot_link.spl`). `build-simpleos-aarch64-efi-esp.shs` compiles `build_fat32_esp.c` automatically when `mcopy` is absent; `qemu-system-aarch64` + `AAVMF_CODE.fd` + `vendor/limine/BOOTAA64.EFI` exist on `thor`. |
| **RV32 RTL External Debug (`rv32_exec_core_no_external_debug_ports_2026-07-22`)** | `examples/09_embedded/fpga_riscv/rtl/rv32_exec_core.vhd`, `test/01_unit/hardware/riscv_bf7_rtl_and_kv260_contract_spec.spl` | RTL Gaps 1 (`clk_en_i`/`halt_i`/`halted_o`), 2 (`dbg_imem_*`), and 3 (`dbg_reg_*`/`dbg_pc`) already landed (2026-11-26), while `.sdn` shard stayed `open`. `ghdl` is absent on `thor`. |
| **ADR-005 `char` Condition (`char_condition_type_check_staged_2026-11-03`)** | `src/compiler/20.hir/exhaustiveness/char_condition.spl`, `doc/04_architecture/adr/ADR-005-text-index-yields-char.md` | Stage 1/1.5 warnings landed; Stage 2 error flip explicitly waits for admitted self-hosted binaries across Windows, macOS, and Linux. |
| **Held Verification TODOs & Stage-2 RSS (`todo:1464`, `1164..1203`)** | `doc/08_tracking/todo/todo_db.sdn`, `scripts/check/check-stage2-parse-rss.shs`, `src/os/kernel/ipc/syscall_{ipc,file}.spl`, `src/os/apps/{sshd/ssh_sftp_v3,dbd/dbd_protocol}.spl`, `src/lib/common/crypto/ed25519_scalar.spl` | `1464` criteria 3 & 4 + `--selftest` run immediately; full Stage-2 RSS awaits HEAD Stage-2 binary. `1164/1166/1167/1171/1172/1182/1183/1186/1191/1203` lack target prerequisites or owner decisions. |

## 2. Tracking Database Findings (`96` Records)

- Zero of the 40 bug shards and 56 TODO rows currently carry `confidence=reviewed` Tracking v2 classifications.
- `doc/08_tracking/todo/todo_db.sdn` is sealed via `todo_db.xxh3_c6364cd50a3df28f.csm`; all per-bug `doc/08_tracking/bug/db/*.sdn` shards are `xxh3` `.csm`-sealed.
- Closing any bug enforces `check-bug-close-evidence.shs` (`close_evidence reproducer=<r> prevention=<p>` with 2 distinct `_spec.spl` files) and `check-bug-status-consistency.shs`; closing a TODO linked to an `open` bug must never violate `check-open-bug-todos.shs`.
