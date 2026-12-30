# Evidence: Wave 3 Lane V4b-apps-tls-compositor (2026-12-26)

- Branch: `work/rel100-sq-V4b-apps-tls-compositor-20261226`
- Base: `origin/release/1.0.0` (`35616a2a05eaef1adf16cd43b43c90c421373d43`)
- Code/Test Commit: `045b995d66c6107f2265b0acf7a68770615f9d26`
- Environment: `linux_aarch64_thor`
- Tooling: `/home/yoon/.local/simpleos-tools/bin` (`clang`/`ld.lld`/`qemu-system-i386`), `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test <spec> --mode=interpreter` (seed sha256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`)

## Summary

| Bug ID | Severity | Old Status | New Status | Reproducer Spec | Prevention Spec |
|---|---|---|---|---|---|
| `simpleos_ps2_key_lost_while_pointer_moves_2026-12-25` | P1 | `verification_pending` | `closed` | `test/01_unit/os/compositor/ps2_byte_order_spec.spl` (9/9 PASS) | `test/01_unit/os/compositor/ps2_byte_queue_spec.spl` (6/6 PASS) |
| `simpleos_server_program_does_not_build_2026-12-24` | P1 | `verification_pending` | `closed` | `test/01_unit/os/tls13/server_alpn_spec.spl` (8/8 PASS) | `test/01_unit/os/tls13/encrypted_extensions_spec.spl` (11/11 PASS) |
| `simpleos_sftp_create_modes_writable_by_all_2026-12-25` | P1 | `verification_pending` | `closed` | `test/01_unit/os/apps/sshd/ssh_sftp_create_mode_spec.spl` (4/4 PASS) | `test/01_unit/os/apps/sshd/ssh_text_utf8_reject_spec.spl` (6/6 PASS) |
| `simpleos_sshd_wipe_secrets_and_revoke_abort_2026-12-25` | P2 | `verification_pending` | `closed` | `test/01_unit/os/apps/sshd/ssh_wiped_secrets_spec.spl` (5/5 PASS) | `test/01_unit/os/apps/sshd/arm64_ssh_request_context_revoke_spec.spl` (2/2 PASS) |
| `simpleos_tls_session_hands_over_zeros_2026-12-24` | P1 | `verification_pending` | `closed` | `test/01_unit/os/tls13/application_record_session_wipe_spec.spl` (4/4 PASS) | `test/01_unit/os/tls13/record13_checked_seal_spec.spl` (21/21 PASS) |
| `simpleos_userlib_call_addresses_2026-12-25` | P2 | `verification_pending` | `closed` | `test/01_unit/os/userlib/call_memory_spec.spl` (9/9 PASS) | `test/01_unit/os/userlib/fs_mount_syscall_bytes_spec.spl` (2/2 PASS) |
| `terminal_uname_text_is_fixed_2026-12-24` | P3 | `closed` | `closed` (unchanged) | `test/01_unit/os/services/sosix_uname_machine_spec.spl` (3/3, lane-l17) | `test/01_unit/os/services/sosix_uname_machine_prevention_spec.spl` (2/2, lane-l17) |
| `simpleos_x86_32_userlib_syscall_missing_2026-12-24` | P2 | `verification_pending` | `verification_pending` | `test/01_unit/os/userlib/syscall_raw_x86_cfg_spec.spl` (1/1, O4) | `test/01_unit/os/kernel/arch/x86_32_interrupt_spec.spl` (5/5, O4) |

## Additional Checks Run

- `test/01_unit/os/compositor/ps2_input_parity_spec.spl`: 5/5 PASS
- `test/01_unit/os/tls13/server_context_wipe_v1_spec.spl`: 1/1 PASS
- `test/01_unit/os/tls13/server_accept_spec.spl`: 37/37 PASS
- `test/01_unit/os/tls13/hrr_connect_flow_spec.spl`: 9/9 PASS
- `test/01_unit/os/tls13/record13_iv_length_guard_spec.spl`: 5/5 PASS
- `test/01_unit/os/apps/sshd/ssh_recv_ring_spec.spl`: 15/15 PASS
- `test/01_unit/os/apps/sshd/ssh_sftp_v3_spec.spl`: 13/17 PASS (all MKDIR/SETSTAT/unsupported/OPEN-attribute cases pass; 4 pre-existing unrelated failures: coalesced second frame, `simpleos_syscall` extern in DBFS round-trip, non-atomic append, retire live VFS object)
- `clang --target=i686-unknown-none -ffreestanding -fno-builtin -nostdlib -fsyntax-only -DBOOT_RUNTIME='"examples/09_embedded/simple_os/arch/x86_32/boot/baremetal_stubs.c"' -I. test/01_unit/os/kernel/boot/baremetal_32bit_call_width_contract_test.c`: PASS
- `sh test/01_unit/os/kernel/boot/baremetal_32bit_boot_link_contract_test.shs x86_32`: PASS
- `sh test/01_unit/os/kernel/boot/baremetal_32bit_extern_width_scan_test.shs x86_32`: PASS (11 declarations match boot runtime)
- Verified compiler cfg mapping (`src/compiler/10.frontend/core/cfg_platform.spl:67`): `i386`/`i686`/`x86` normalize to `@cfg(x86)`.

## Residual / Follow-Up Notes

- `simpleos_server_program_does_not_build_2026-12-24`: All `Tls13ServerConfig` ALPN negotiation fields and handshake behavior tracked by this `release/1.0.0` record are verified green. Upstream `ormastes/simple-os` keeps the broader `apps/servers_user/main.spl` arm64 build open separately.
- `simpleos_sftp_create_modes_writable_by_all_2026-12-25`: Follow-up items remain for strict operator umasks, `confined_mkdir` initial mode, and the 4 pre-existing unrelated failures in `ssh_sftp_v3_spec.spl`.
- `simpleos_userlib_call_addresses_2026-12-25`: Kernel-side buffer copying for syscalls 37, 38, 40-42, 90, 96, 97 and `read_log` (call 91, upstream `a70e07df`) are separate follow-up TODOs.
- `simpleos_x86_32_userlib_syscall_missing_2026-12-24`: C-level `i686` contract checks all pass on `thor` and `syscall_raw.spl` now declares `@cfg(x86) fn syscall(...)`. Kept `verification_pending` because `thor`'s Rust seed lacks `--features llvm` and cranelift does not support `i686-unknown-none`, so `native-build --backend llvm --target i686-unknown-none --entry-closure` of `os_entry.spl` + `qemu-system-i386 -kernel` smoke cannot run on `thor`. Note also `rt_x86_32_trigger_int80` returns `RuntimeValue` (`uint64_t`) in `baremetal_stubs.c` while Simple callers declare `-> i32` (low 32 bits in `eax`).
- `simpleos_sshd_wipe_secrets_and_revoke_abort_2026-12-25`: Native `--mode=native` spec run is blocked on `thor` because the Rust bootstrap seed emits no MC/DC probes; verified via interpreter specs plus direct source inspection of `ssh_cipher_live.spl`, `arm64_ssh_request_context_owner.spl`, and `sha256.spl`.
