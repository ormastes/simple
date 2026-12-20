# Subsystem plan 2 — handover (2026-12-11)

Plan and per-pass results: `subsystem2_simpleos_devices_platforms_2026-12-11.md` (§7 pass 1, §8 pass 2, §9 other-host TODOs). This file is the entry point for the next session: what landed, what is in flight, what is blocked on whom, and how to continue.

Pass host: Linux **aarch64** (14 cores, shared). `bin/simple` is the bootstrap CLI (`compile`/`native-build` only), so every spec run used the Rust seed `bin/local/simple test <spec> --mode=interpreter` — none of the evidence below is self-hosted-runner evidence.

## 1. Landed on `release/1.0.0`

| PR | Content |
|---|---|
| #16026 | plan document |
| #16028 #16029 #16031 #16032 #16033 | pass 1 lanes W/A/I/T/H |
| #16041 | pass 1 tracker claims + plan §7 |
| #16048 | 3 bug shards sealed, 16 renamed to their row ids (`bug-db-shard.shs check` PASS) |
| #16051 #16054 #16058 #16060 #16074 | pass 2 lanes |
| #16077 | pass 2 tracker claims + plan §8 |
| #16079 | `@allow(primitive_api)` on `os.tools.strict_decimal` (fix for #16060's gate) |
| #16099 | tracked `bin/.simple-host-executable.shs` refreshed from `scripts/lib/host-executable.shs` |
| #16106 | TODO 1151–1203 (other-host work) + plan §9 |
| #16114 | struct receiver registry grows in chunks; SyscallId 116–119 names restored (dropped by snapshot `4edef8fab8e`); netcat bytes ≥ 0x80 → `?` |
| #16115 | x86_64 ring-3 C table routes syscalls 88/89 through one shared exact BDF/BAR capability predicate |
| #16116 | advisory push row `push-unbacked-extern-target-windows`; `bootstrap-pin-prune.shs` removes read-only pins and FAILs on leftovers; `vcs.md` fixture count |
| #16120 | rv64 OpenSBI real-firmware gate finds Debian/`~/.local/simpleos-tools` `fw_dynamic.bin` |

All were admin-merged (owner direction) while the required check was queued. Post-merge verdicts read so far: pass on #16026 #16028 #16029 #16031 #16032 #16033 #16041 #16048 #16051 #16054; fail on #16058, #16060, #16077, #16115 — #16060's own finding is fixed by #16079; the others failed only on rows outside their files (stale `todo_db.sdn` seal and `sdn-seal-lib.shs` host-construct count `4 -> 5` from other sessions' commits `4e5c79545ea`/`d95330c70ac`). Tip `check-sdn-crc32-sealed.shs --rev HEAD` PASS. Still to read: #16074 #16079 #16099 #16106 #16114 #16116 #16120 (`gh pr checks <n>`).

## 2. Record state (59)

- **Verification-pending (5)**, claim `waiting_verify`, session `claude-rel100-ss2-20261211`: `simpleos_initramfs_role_digest_validation_gap_2026-08-20`, `starfive_dtb_policy_rv64_object_link_2026-08-20`, `vfs_l5_fat32core_open_faults_on_new_file_write_2026-08-31`, `simpleos_loader_owned_image_token_gap_2026-08-20`, `simpleos_privileged_load_consumer_gap_2026-08-20`. Close each with `sh scripts/check/bug-claim.shs done <id> claude-rel100-ss2-20261211 --pr <n>` once its "still required" item in plan §7/§8 is produced, or `release` it to hand it over.
- **Other owner (1)**: `optional_scalar_unwrap_returns_box_address_baremetal_2026-08-31` (`waiting_verify`, session `4aff610a`).
- **Open (53)**: each has a `[host: …]` TODO 1151–1203 naming the host and evidence still needed (plan §9). Nothing was closed.

## 3. Decisions needed (owner)

1. **rv64 `smoke_entry.spl` prints a pass receipt without running the program.** `examples/09_embedded/simple_os/arch/riscv64/smoke_entry.spl` prints `FS_PROGRAM_END rc=37 reaped=true` with no execution and calls `rv64_legacy_fs_exec_disabled_v1()`, defined nowhere. Cause: stale snapshot `e274cd33719` on main (2026-08-27) deleted the fail-closed policy function (added by `d96c675100f`, 2026-08-25) and its receipt but kept the call, and added `check-rv64-real-fs-exec-wiring.shs`; transplant `88aac2ffe28` (2026-09-29) carried it to the release line. Receipt `RV64_LEGACY_FSEXEC_DISABLED reason=missing-loader-authority-token` is still required by `qemu_systest_contract.spl:151`, `rv64_streamed_fat_elf_loader_contract_test.shs:38-41`, `check-rv64-inline-asm-operand-transport.shs:83-88`, `sosix-qemu-windows-descriptors.ps1:68` (all `b81cd5afd72`, 2026-08-21) and `qemu_systest_contract_spec.spl:105` (`d20b32da44b`, 2026-11-22); `rc=37` by `check-rv64-real-fs-exec-wiring.shs` and `platform_target_catalog.spl:377`. **Recommended:** restore the function and export in `riscv64_authenticated_media_policy.spl` from `d921e11599e`, print the receipt and delete `smoke_entry.spl:104-106`, swap the receipt into `platform_target_catalog.spl:376-377`, and retire `check-rv64-real-fs-exec-wiring.shs` plus its `repo-hygiene.yml:356` caller (removes a gate — owner call). Unblocks the last red case of `sosix_qemu_remaining_owners_spec` (3/4).
2. **Syscall 20 copied-service `arg2` is unvalidated, and cannot be range-checked as is.** In-kernel netstack (`kernel/net/driver_shim.spl:303` → … → `proto_helpers.spl:57-63`) and VFS (`vfs_service.spl:652-665`) send kernel heap pointers on that path; x86_64 links the kernel at `0xFFFFFFFF80100000` (`arch/x86_64/linker.ld:32`). Needs kernel callers separated from ring-3 callers before a check can be added.
3. **TODO 970** (Linux service multi-agent incarnation): loan model (per-agent loans vs one table in `machine_authority_v1.spl`), capacity owner, per-incarnation agent bound, epoch-close rule. The doc has no acceptance criteria; the cited `DESIGN.md` is not in the tree.
4. **Native test runner vs native-build**: runner always passes `--threads 1` (`native_compile_contract.spl:135`, `test_runner_execute.spl:1270`), native-build refuses a 1-worker pool (`file_worker_pool_refusal.spl:500`); both defaults are pinned by specs. This is why `test_runner_native_backend_spec` fails on Linux aarch64 (bug `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30`).
5. **rv64 guest-boot gate wants a riscv64 cross-GCC** (`ERROR — nothing was checked: no riscv64 cross-gcc`), which conflicts with the never-GCC rule; needs a clang/lld path.
6. **Other session's scratchpad** `/tmp/claude-1000/-home-yoon-dev-simple/12c087ee-…` holds 98 GB (its worktrees, some used today); not touched.

## 4. QEMU on this host

- QEMU 8.2.2: `~/.local/simpleos-tools/bin/qemu-system-{x86_64,i386,aarch64,arm,riscv32,riscv64}`.
- Firmware: x86_64 OVMF `~/.local/simpleos-tools/root/usr/share/OVMF/OVMF_CODE_4M.fd` + `OVMF_VARS_4M.fd`; aarch64 AAVMF `/usr/share/AAVMF/AAVMF_CODE.fd` + `AAVMF_VARS.fd`; RISC-V OpenSBI `~/.local/simpleos-tools/root/usr/lib/riscv64-linux-gnu/opensbi/generic/fw_dynamic.bin`. No IA32 OVMF checked yet.
- `/dev/kvm` exists but this user is not in group `kvm`: everything runs under TCG. Run one guest at a time under a wall timeout.
- Results so far (lane QA, aarch64/riscv64): aarch64 Limine kernel builds with the Rust seed (`build/os/aarch64_limine/kernel.elf`, 168 KB); `check-simpleos-aarch64-hello-world-in-guest-efi.shs` **PASS** — a seed-compiled hello world ran in-guest under EDK2/AAVMF pflash → `BOOTAA64.EFI`; `check-simpleos-riscv64-opensbi-real-firmware-boot.shs` **PASS** after #16120 (OpenSBI v1.7 banner, 12 s); SOSIX rv64 matrix preflight `blocked: missing-spec-runtime:bin/simple`.
- Lane QX (x86_64 OVMF): hello-world OVMF gate `rc=2` (not yet diagnosed); the VFS FAT32 runtime gate had built its 512 MiB image and kernel (`build/os/simpleos_vfsrt_uefi.elf`, Rust seed) and was booting when this was written — its verdict decides `vfs_l5_fat32core_open_faults_on_new_file_write_2026-08-31`.
- In-flight worktrees (scratchpad, cleared on reboot): `/tmp/claude-1000/s/530168897478/scratchpad/qx` (branch `work/rel100-ss2-qemu-x86-20261211`, outputs `qx-out/`) and `qa` (branch `work/rel100-ss2-qemu-arm-rv-20261211`, outputs `qa-out/`).

## 5. Open findings (not fixed)

- `syscall_device_bar_authority_spec` 0/6 and `syscall_shim_interpreter_init_spec` (killed by signal) are red on base.
- `syscall_spec` dies by signal with 0 executed; `ipc_spec` 21/31; `ipc_port_destroy_spec` 2/4 — all red on base.
- Seed interpreter reads a top-level enum `as u64` cast as 0 (`src/compiler_rust/compiler/src/interpreter/expr/casting.rs:172-187`).
- `check-no-direct-rt.shs --roots src` red on the tip (6384 vs baseline 6290), independent of these PRs.
- Struct receiver registry lookup is a locked linear scan over all chunks; field access slows as live structs grow.
- `check-c-runtime-compiles-push.shs` fails on aarch64 for four arch-specific files (`bitmap_rvv.c`, `http_rvv.c`, `rt_freestanding_utf8_raw_index_qemu_probe.c`, `simd_x86_qemu_freestanding_test.c`).
- Pre-push hook was not installed in this clone until `scripts/setup/setup.shs` ran mid-session: pushes of #16026–#16079 ran no local gates. Local tier still reports RUSH (no CI receipt signing key).

## 6. How to continue

1. `git fetch origin release/1.0.0` and read §1's pending verdicts with `gh pr checks <n>`.
2. Pick work by host from TODO 1151–1203 (`grep -n '\[host: ' doc/08_tracking/todo/todo_db.sdn`); claim the TODO with `scripts/check/todo-claim.shs claim <id> <session>` and the bug with `scripts/check/bug-claim.shs claim <bug> <session>`.
3. On this host the next QEMU steps are: diagnose the x86_64 hello OVMF `rc=2`, finish the VFS FAT32 OVMF gate, then the OVMF rows of TODO 1158–1190; aarch64 rows can reuse the PASSing AAVMF recipe.
4. Land through `work/<topic>` PRs onto `release/1.0.0`; tracker rows and `.csm` seals with a single writer per pass.

## Follow-up — LLVM RISC-V guest boot (Codex)

- Replaced the cross-GCC-only probe and OpenSBI build with Clang's freestanding RISC-V target, LLD, LLVM objcopy, and OpenSBI `LLVM=1`. The pinned v1.4 firmware, actual early boot sources, forbidden-flag checks, and eight-marker verdict are unchanged.
- Linux aarch64 live run: `PATH="$HOME/.local/simpleos-tools/bin:$PATH" RV64_GUEST_TIMEOUT=30 sh scripts/check/check-simpleos-riscv64-opensbi-guest-boot.shs` exited 0. Four serial evaluator fixtures passed; eight live markers passed, including BSS, data, rodata, FDT, SBI and guest completion under real `fw_payload` firmware. Serial: `build/verify/simpleos-riscv64-opensbi-guest-boot/serial.log` (local artifact).
- SPipe scenario: `test/03_system/app/simpleos/feature/simpleos_rv64_opensbi_guest_boot_spec.spl`, **BLOCKED**. The installed release runtime reports `unknown command 'test'`; do not count the shell gate result as an SSpec result. This change is not yet release-admitted.
- The live probe evidence resolves the GCC-only gate issue in §3 item 5 locally, not the outstanding target-specific TODOs or full-kernel boot requirements.
- Stage 2 diagnostic: copied the pinned `fc692e0cd66f` self-hosted candidate to `/tmp/codex-ss2-runtime/simple`; `test` returns `CORE-E-OPTIONAL-TOOL` because `simple_test_runner` is not installed. The direct runner-source invocation reached HIR/representation checking but timed out after 180 seconds (exit 124; `/tmp/codex-rv64-spipe-source.log`). No executed SSpec count was obtained. The bounded 600-second diagnostic retry completed HIR in 173 seconds and exited 1: `unbound extern function: rt_process_run (no runtime binding)` at `src/app/test_runner_new/main.spl:51:8` (`/tmp/codex-rv64-spipe-source-long.log`). No SSpec cases ran. This is a Stage 2 runtime/optional-tool blocker, not a guest-boot test failure; Stage 4 admission evidence remains missing.

### Runner follow-up (2026-12-12)

The pinned fc692e0cd66f bootstrap contains a standalone `simple_test_runner` under `stage2-compiler-tests/.../outputs/compiler-tools/stage2/.../tr/`. Set `SIMPLE_BINARY` to the corresponding `stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`. In the release worktree the interpreter reached the spec and failed on the missing `rt_process_run` binding. The LLVM backend refused a single worker. The interrupted two-worker run left a compile snapshot but no recoverable test verdict. A duplicate interpreter run was stopped manually. The retry budget is exhausted. Keep this gate open until there is evidence that both cases executed and passed.

### TODO 1215 verification on 2026-12-13

The binding fix passed a direct process regression in [#16540](https://github.com/ormastes/simple/pull/16540).
[Hosted run 48980038950](https://github.com/ormastes/simple/actions/runs/48980038950)
passed the shell gates. The two SPipe cases remain open.

On Linux aarch64 at checkout `7ec0308e6d55`, the standalone runner from
`8ae6fa5f8144` selected the admitted Stage 2 compiler from `20c3a4a7795e`.
The compiler SHA-256 matched its admission record. The interpreter run used
`--assert-ran --no-cache --no-db --no-session-daemon --timeout=600 --verbose`,
a private OpenSBI v1.4 checkout and a 30-second guest timeout.

The runner exited 1 after 136.217 seconds. Its file verdict was
`outcome=ERROR executed=0 passed=0 failed=1 dropped=1 unrun=1 reason=bdd-evidence-unavailable`.
The serial evaluator created fixture files. No guest serial log was produced.
The runner reported child exit 1 without the underlying error. Capture the
child output before attributing this to a specific assertion or to QEMU.
Require two executed and passing cases before closing TODO 1215.
