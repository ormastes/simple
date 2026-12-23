# SimpleOS 1.0.0 qualification handover

The implemented fixes and blocked TODOs are merged into `release/1.0.0`.
Production qualification remains open. The tracking update merged at
`2e239546b4f`. Check the current branch before starting a new build.

## Landed fixes and evidence

| Area | Merged PRs | Evidence |
|---|---|---|
| FAT32 and descriptor flags | #19056, #19065, #19102, #19107, #19117 | ARM64 QEMU admission and descriptor tests passed. Focused native images covered allocation, mirror and directory write failures. |
| FAT32 journal | #19165, #19387 | Focused native disk images covered read errors, interrupted mirror updates, pending transactions and mounted cache refresh. |
| ARM64 VirtIO networking | #19165, #19339 | QEMU DHCP and tagged-array runtime ARP passed. The complete Simple guest passes since #19516 (see below). |
| ARM64 string ownership | #19414 | Seven QEMU lifetime checks passed. The complete filesystem guest link remains unverified. |
| Release tracking | #19473 | TODOs 1576–1583 recorded as blocked with resume conditions. 1576 and 1580 have since passed in QEMU. |

Linux X11 window lifecycle and occlusion passed under software rendering.
Build evidence is retained under `build/arm64-virtio-poll-dispatch/`,
`build/arm64-replace-reentry/` and `build/sol-fat32-spipe-native/`.
These paths are local to the verification workspace.

## Remaining work

Estimates are hands-on engineering days, with GPU and Windows access assumed.
A parallel pass is roughly 5–10 engineering days of elapsed working time.
Hardware access, driver repair and new failures can extend that schedule.

| TODO | Work | Estimate | Completion evidence |
|---|---|---:|---|
| 1576 | ARM64 guest link and boot | done in QEMU | Default internal linker and LLD links, QEMU boot and Simple ARP receipts captured (see below). |
| 1577 | SPipe with MC/DC | measured; decided, not landed | FAT32 driver coverage is complete natively (see below). The owner decided on 2026-12-23 that one spec only reports incomplete MC/DC and one combined release check requires it in full. The implementation is on branch `work/rel100-mcdc-report-only` and is not landed. |
| 1578 | Linux CUDA/Vulkan | 1–3 days | Execute CUDA compute and verify hardware Vulkan rendering with device evidence. |
| 1579 | Native Windows | window, input and pixels pass on a hosted runner; GPU rendering blocked | See [Windows hosted result](#windows-hosted-result-todo-1579). Still open: a Simple application, and hardware rendering on a Windows machine with a GPU. |
| 1580 | FAT32 power-loss recovery | done in QEMU | All 141 power-cut states recover (see below). |
| 1581 | Performance (now tracked in simple-os) | 1–3 days | Record boot, rendering and I/O results against release criteria. |
| 1582 | Defensive security (now tracked in simple-os) | 2–4 days | Verify isolation, permission enforcement and malformed input rejection. |
| 1583 | Release CI | 0.5–2 days | Obtain a clean structural and contract check on the release candidate. The file-type check passes since 2026-12-23: the owner accepted the 241 existing Python and shell scripts for 1.0.0, and a new or edited one still fails. A full passing run is still needed. |

## Design for the remaining work (2026-12-23)

Architecture for every open row, with the owner decisions each one needs:
[remaining qualification design](../../../04_architecture/os/simpleos/simpleos_rel100_remaining_qualification.md).
The compiler defect that stops the Cosmos ARM32 image has its own design:
[LLVM 32-bit aggregate slot layout](../../../04_architecture/compiler/backend/llvm_32bit_aggregate_slot_layout.md)
([bug](../../../08_tracking/bug/llvm_32bit_target_i64_struct_field_one_word_2026-12-23.md)).
Both are proposals and are not approved. Only the parts of the first design that
need no owner decision have been started: checks that now fail closed, and the
Thor readiness record below.

## ARM64 guest result (TODO 1576)

The unaligned branch came from `crt0.S`: the `.asciz` boot messages ended on an
odd byte, so `arm64_enter_user_virtual` and `arm64_user_exit_resume` were at
0x2a3 and 0x32b. The linker was correct to reject them. The code is now
realigned, and the guest defines the `rt_object_unscoped` and
`rt_object_release_ok` functions that current compilers emit.

`virtio_net_probe_entry.spl` then built, booted and printed
`rx:ok kind=arp-reply frames=1` and `TEST PASSED`. Limits of that run:

- Compiler: the admitted Stage 2 binary of 2026-12-22 (SHA-256 prefix
  `77ef6faed7fd5554`). The deployed `bin/simple` of 2026-12-02 does not
  recognize dotted `.spl_start` names. Its image links with LLD, then boots to
  `No spl_start() found`. Redeploy before using it for guest builds.
- Linker: both the default internal linker and `SIMPLE_LINKER=lld` pass with that
  compiler. With the deployed compiler, the internal linker did not finish
  within 550 seconds.
- Linker script: `--linker-script` is ignored for this target, and a changed
  script selection reuses a cached link. See the
  [GOT placement bug](../../../08_tracking/bug/boot_linker_nested_got_placed_after_nobits_2026-12-22.md)
  before testing another script.
- Mode: not a sealed build. `SIMPLE_NO_STUB_FALLBACK=1` also forbids `malloc`
  and `rt_alloc`, which this guest implements and uses.
- Boot: QEMU `-kernel`, which is not real-firmware or board evidence.
- Open gap: the ARM64 guest does not define `rt_enum_release_fresh`. An entry
  that drops a fresh `Result` or `Option` may fail to link.

## ARM64 guest C alignment and host checks (22 December, later pass)

The FAT32 flush-retry check timed out after its first sector read. The cause was
not the flush injection: the default mode and the commit that added the check
hang the same way. Before the MMU is on, RAM is Device memory, and an unaligned
access faults even with `SCTLR_EL1.A` clear. Clang 23 at `-O2` merges the FAT32
BPB byte loads into an unaligned `ldrh` in `rt_arm_fat32_probe_bpb_from_virtio`
(ESR `0x96000021`). The production compile command had the same exposure, so the
fix is in the source: `baremetal_stubs.c` is compiled with strict alignment
through one `#pragma clang attribute`. Its `llvm-size` text grows from 236,574 to
291,362 bytes at `-O2`. `value_runtime_owner.c` had the same fault in
`rt_raw_i64_to_string` for integers of nine or more digits and has the same fix.
The string lifetime check now covers it.

Host: aarch64 Linux, clang 23.1.0, QEMU 11.1.1. Same commit, before and after:

| Check | Before | After |
|---|---|---|
| `virtio-fat32-persistence` (both modes), `gpu-scanout` | guest fault, timeout | pass |
| `virtio-net-dhcp` (both modes) | guest fault, timeout | pass, with the same rule in the two test fixtures |
| `el0-fsync`, `el1-permissions`, `fd-flags`, `load-segments`, `mmap-exhaustion`, `ram-fd` | did not link: the host clang default linker, mold, rejects the kernel script | pass, with LLD selected in the check |
| `fat32-preopen`, `fat32-reject` | `mcopy` missing on the host | pass, with LLD selected and `mtools` on PATH |
| `runtime-owner-contract` (both modes), `arm64-virtio-input-preflight` | pass | pass |
| `unified-boot-contract` | no firmware found | pass under EDK2 and `-kernel` with QEMU's bundled `edk2-aarch64-code.fd` in `AAVMF_CODE` and `edk2-arm-vars.fd` in `AAVMF_VARS` |

The boot contract uses a small probe, not the Simple guest. None of this is
board evidence.

The Simple ARP guest, built with the admitted Stage 2 `fa574743` and
`SIMPLE_LINKER=lld` before the `value_runtime_owner.c` change, booted with
`-kernel`, printed `TEST PASSED` and took no data abort. Limits:

- With that compiler the default internal linker exceeded a 20 GB memory cap, on
  this tree and on the unmodified base. The pass recorded above used `77ef6fae`.
- The compiler does not request strict alignment for objects it generates from
  Simple source. No fault was seen, but this was not assessed.

`fat32_atomic_replace_recovery_spec.spl` (TODO 1577, 1580) ran 0 examples on the
same Stage 2 binary: `unbound extern function: spl_mutex_create`. Bind it in the
interpreter ABI before retrying. PR #19535 does not include it.

`check-arm64-user-trampoline-alignment.shs` now passes. It expected program
arguments in `x5` and `x6`, which no code used: `argc` and `argv` go on the user
stack. The real defect was that both EL0 entry paths left kernel values in the
registers, including the page-table root. They now clear all general and vector
registers, and `el1-permissions` checks this from a running EL0 program.

## FAT32 power-cut result (TODO 1580)

`scripts/check/check-simpleos-arm64-fat32-replace-powercut.shs` ran 141
power-cut states, each in a fresh ARM64 QEMU process with `-kernel` boot. All of
them passed: the volume mounted, and the disk outside the journal matched the
expected OLD or NEW disk byte for byte. The guest was built with the admitted
Stage 2 compiler (`77ef6fae`) and `SIMPLE_LINKER=lld` from the
sources of #19622, with `JOBS=3 BOOT_TIMEOUT=240`. The acceptance spec passes 10 of 10 on the Rust seed.

- **Fixed:** a torn first journal header stopped the volume from mounting. Setup
  now writes an empty journal record, which the owner approved. An older volume
  that is already in that state still refuses to mount. See
  `doc/08_tracking/bug/fat32_torn_first_journal_header_blocks_mount_2026-12-22.md`.
- **Fixed:** the VirtIO block driver gave up after less than 0.5 s, so a slow host
  flush looked like a failed mount and up to 16 states failed on a busy disk. See
  `doc/08_tracking/bug/virtio_blk_timeout_counts_polls_not_time_2026-12-22.md`.
- **Known limit:** if a sector of the older journal bank accepts writes but cannot
  be read, the next replacement fails and the volume then refuses to mount until
  the sector is readable. No data is lost.
- **Fixed on the way:** the ARM64 VirtIO driver could not write a sector, and
  the guest runtime misread small `[u32]` values, compared arrays by address and
  could not read bytes of raw C strings.
- **Build trap:** `native-build` can restore an old kernel after a boot C change.
  See `doc/08_tracking/bug/native_build_link_reuse_ignores_simpleos_boot_c_2026-12-22.md`.
- **Not covered:** the public database protocol, real firmware, a physical board.

## FAT32 test coverage (TODO 1577)

All 14 FAT32 unit specs that build natively pass with MC/DC on, and together
cover 843 of the 844 required conditions of `src/os/kernel/fs/_Fat32Filesystem/`
and `fat32_atomic_replace.spl`, with no exclusions. The last condition was
redundant and has been removed. Counts per spec are in
`doc/08_tracking/bug/native_mcdc_recorder_overflow_and_repeats_2026-12-22.md`.

- The specs were built and measured one by one with local scripts. The normal
  test command cannot do this until branch `work/rel100-mcdc-report-only`
  (92c632e24ed, which contains the earlier `work/rel100-mcdc-snapshot-scope`
  commit c228bfdfb6b) lands. PR #19567 was closed on 2026-12-22 by the draft
  time limit, not rejected. The owner has since decided: a single spec only
  reports incomplete coverage, and one combined release check requires it in
  full. The branch's combined check is not yet called by any gate and accepts
  a shrunken condition count; see the design below.
- `fat32_fd_table_spec.spl` cannot be built natively yet. It passes in the
  interpreter.
- The work found driver bugs that hid files or acted on the wrong file; they are
  fixed. Remaining risks:
  `doc/08_tracking/bug/fat32_directory_change_open_risks_2026-12-22.md`.
- The power-cut matrix still passes 141 of 141 with this driver.

## Thor GPU readiness record (TODO 1578)

Run on 2026-12-23 on the Thor host (aarch64 Linux), base commit `6dcc4d6560d`,
clang 23. TODO 1578 stays blocked: neither check reached a pass, and neither
got as far as testing a device.

`check-cuda-device-query-native.shs`, exit 2. The two inputs it needs, the
native probe and `build/sffi/libsimple_gpu_cuda.so`, are not built on this host,
so no CUDA device query was executed:

```text
ERROR — nothing was checked (usage: <probe-bin> <provider.so> [name])
```

`check-processing-ir-vulkan-break-even.shs`, exit 1. It stopped before device
admission because `spirv-val` is not installed:

```text
processing_ir_vulkan_status=unavailable
processing_ir_vulkan_reason=spirv-val-missing
```

The Vulkan producer that check had compiled was then run by hand with the
check's default arguments. This is not a result of the check. Exit 3:

```text
processing_ir_vulkan_offload_status=fail
processing_ir_vulkan_offload_reason=physical-vulkan-device-unavailable
```

No cause is established. To get a device result from both checks, build the CUDA
probe and provider and install `spirv-val`. If the producer itself fails, the
Vulkan check exits 1 and prints nothing; the reason is only in
`producer.out` in its build directory.

These are not hardware evidence for this TODO, and now say so in their output:
`check-gui-vulkan-window.shs`, `check-gpu-runnable.shs` and
`check-simpleos-arm64-wm-vulkan-pixel-evidence.shs`.

## Windows hosted result (TODO 1579)

[Run 51220915988](https://github.com/ormastes/simple/actions/runs/51220915988)
passed on 2026-12-23 at `6ad9e482530`, class `windows-hosted-runner`, image
`win25-vs2026 20261213.340.1`:
`PASS: windows-hosted-runner window, posted input and GDI pixels`. A visible
320x240 window received posted key, character, wheel and click messages. All
76,800 pixels read back from the screen matched, before and after the click. The
run's artifact holds the logs and images.

This covers the C runtime's `hosted_win32.c` only: no Simple application, GPU,
DirectX or swapchain. The owner has not confirmed that this class closes the
window and input part of the TODO (OD-4).

## Parallel execution

- Run compiler and CI investigation independently. The SPipe runner progressed
  through source admission and worker allocation, then failed because explicit
  streaming requires MC/DC off. Qualify an execution route that preserves
  required coverage. PR #19414 also recorded a failed structural gate.
- Run GPU and Windows verification on their own hosts. Thor was visible to
  `nvidia-smi`, while CUDA initialization reported no usable device and the
  NVIDIA Vulkan ICD failed to initialize.
- Run filesystem fault qualification and supported performance and security
  checks in parallel where their fixtures boot. Record only executed results
  against the corresponding TODO. Standalone SimpleOS forward ports are tracked
  in the agent task notes.

## References

- [TODO database](../../../08_tracking/todo/todo_db.sdn)
- [QEMU verification guide](../../../07_guide/platform/simpleos/qemu_system_tests.md)
- [Failed structural CI job](https://github.com/ormastes/simple/actions/runs/50945849536/job/157272969059)
- [Blocker tracking PR](https://github.com/ormastes/simple/pull/19473)
