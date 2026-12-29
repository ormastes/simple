# W2-C: FreeBSD QEMU Smoke & Verification Probe (2026-12-29)

- **Lane:** W2-C (`work/w2-freebsd-qemu-vp-20261229`)
- **Base commit:** `fe6bcb225e28` (`origin/release/1.0.0`, tip moved past prompt baseline `bb590fa7a8481478dd48ef25c716658e1fbd61f6` with PR #22086)
- **Host:** Linux `aarch64` (`20` CPUs, `121Gi` RAM / `68Gi` available, `/dev/kvm` accessible by user `yoon` in group `kvm`, `qemu-system-aarch64`, `qemu-system-x86_64`, `qemu-img`, `xorriso`, `rsync`, `ssh`, `timeout`, `sha256sum`)
- **Disk guard (`>= 75 GiB` free):** `/home/yoon` reported `91G` free at start, `87G` free at preflight, `84.85 GiB` before guest probe, `83.56 GiB` after guest probe and overlay cleanup (~`8.56 GiB` margin above floor; shared host with concurrent sibling QEMU lane).
- **Verdict summary:**
  - `scripts/check/check-freebsd-bootstrap-qemu.shs --smoke` (FreeBSD 14.4 `arm64`, KVM): **PASS** (`33s`).
  - `smf_aarch64_elf_relocations_dropped_2026-11-13`: **HELD `verification_pending`** (`blk_freebsd_arm64_smf_exec` still unrun; no FreeBSD `arm64` Simple seed binary is cached on host, and building `rust` + `llvm23` + `src/compiler_rust` (`1.6G`) inside the guest would likely breach the `75 GiB` disk floor).
  - `stage3_scv_inventory_noncanonical_2026_09_20`: **HELD `verification_pending`** (`blk_freebsd_cold_readback` still unrun; requires FreeBSD 14.4 `amd64` Stage 2 & Stage 3 cold-init under TCG on this `aarch64` host, historically ~2 h 50 min and 26.3–28.4 GiB compiler RSS, plus full toolchain/build disk footprint exceeding the `~8.56 GiB` headroom above the `75 GiB` floor).
  - `#374` (FreeBSD jail-backed Simple Container lifecycle): **NOT CLOSABLE / FEASIBILITY PROBED** (kernel `jail(8)` syscall executes in FreeBSD 14.4 `arm64` guest, but `ocijail`/`podman` are missing, `kern.racct.enable=0`, no FreeBSD Simple binary exists, and `jail(8)` wraps child exit `42` into exit `1`).

## 1. Cached Admitted FreeBSD Media (no download performed)

Found offline in `~/.simple/qemu/images/freebsd/`:

- `FreeBSD-14.4-RELEASE-arm64-aarch64-BASIC-CLOUDINIT-ufs.qcow2` (`2309095424` bytes)
  - Sidecar SHA-256: `33160f9c6a3047ce57d3f38ffd4e12bfd32866f89c230b2e22ba8eb95981831b`
- `FreeBSD-14.4-RELEASE-amd64-BASIC-CLOUDINIT-ufs.qcow2` (`2652110848` bytes)
  - Sidecar SHA-256: `ca504bb1bcb88a69334f2679a3b07965a35854bc3f6848fda0e090a3989ca557`
- UEFI firmware: `/home/yoon/.simple/qemu/firmware/QEMU_EFI.fd`
- SSH keypair: `~/.ssh/id_ed25519_fbsd_qemu` / `.pub`
- No prebuilt FreeBSD `simple` binaries were found under `bin/release/` or `build/`.

## 2. Canonical FreeBSD QEMU Preflight & `--smoke` Output

Preflight command:

```sh
QEMU_ARCH=arm64 QEMU_MEM=8G QEMU_CPUS=4 QEMU_PORT=2222 \
QEMU_HOST_FREE_FLOOR_GIB=75 \
QEMU_SSH_PUBLIC_KEY="$HOME/.ssh/id_ed25519_fbsd_qemu.pub" \
QEMU_SSH_PRIVATE_KEY="$HOME/.ssh/id_ed25519_fbsd_qemu" \
QEMU_SSH_TIMEOUT=300 \
sh scripts/check/check-freebsd-bootstrap-qemu.shs --smoke --preflight
```

Exact output:

```text
freebsd_qemu_preflight_status=pass
freebsd_qemu_preflight_checks=27
freebsd_qemu_preflight_order=mode,port,user,memory,disk_size,host_free_floor,host_free_space,cpus,phase2_backend,phase2_jobs,phase2_build_threads,phase2_test_workers,phase2_isolation,ssh_timeout,root_ssh_timeout,timeout,architecture,qemu_system,qemu_img,ssh,rsync,iso_tool,admitted_media,ssh_public_key,ssh_private_key,workspace
freebsd_qemu_preflight_reason=none
```

Smoke command (`33s`, exit `0`):

```sh
timeout 420 env QEMU_ARCH=arm64 QEMU_MEM=8G QEMU_CPUS=4 QEMU_PORT=2222 \
QEMU_HOST_FREE_FLOOR_GIB=75 \
QEMU_SSH_PUBLIC_KEY="$HOME/.ssh/id_ed25519_fbsd_qemu.pub" \
QEMU_SSH_PRIVATE_KEY="$HOME/.ssh/id_ed25519_fbsd_qemu" \
QEMU_SSH_TIMEOUT=300 QEMU_SMOKE_TIMEOUT=300 \
sh scripts/check/check-freebsd-bootstrap-qemu.shs --smoke
```

Exact output:

```text
FreeBSD QEMU Bootstrap Check (smoke mode)

[1/7] Prerequisites
  ✓ qemu-system-aarch64 found
  ✓ aarch64 EFI firmware: /home/yoon/.simple/qemu/firmware/QEMU_EFI.fd
  ✓ qemu-img found
  ✓ ssh found
[2/7] SSH key
  ✓ SSH public key: /home/yoon/.ssh/id_ed25519_fbsd_qemu.pub
  ✓ SSH private key: /home/yoon/.ssh/id_ed25519_fbsd_qemu
[3/7] Base image
overlay_filesystem_path=/home/yoon/dev/wt-w2-freebsd-qemu/build/freebsd/vm
overlay_available_bytes=93272039424
overlay_required_bytes=80530636800
  ✓ Admitted base image: /home/yoon/.simple/qemu/images/freebsd/FreeBSD-14.4-RELEASE-arm64-aarch64-BASIC-CLOUDINIT-ufs.qcow2
[4/7] Cloud-init ISO
  ✓ Cloud-init ISO: /home/yoon/dev/wt-w2-freebsd-qemu/build/freebsd/vm/freebsd-cloudinit-seed.iso
[5/7] QEMU overlay + start
  ✓ Overlay created (48G virtual): /home/yoon/dev/wt-w2-freebsd-qemu/build/freebsd/vm/freebsd-run.overlay.qcow2
  ✓ QEMU started (pid=2031038, accel=kvm)
[6/7] SSH connectivity
  → Waiting for SSH (up to 300s)...
  ✓ SSH connected as freebsd in 10s
  ✓ Remote: FreeBSD 14.4-RELEASE
  → Waiting for root SSH (up to 120s after initial connect)...
  ✓ Root SSH available (after 0s)
[7/7] Bootstrap (smoke)
  ✓ clang available in VM
  ✓ Trivial C compilation works
  → Requesting guest shutdown

FreeBSD arm64 QEMU smoke PASS
```

Note: The smoke script automatically removed `freebsd-run.overlay.qcow2` and `qemu-serial.log` after `SCRIPT_OK=1`.

## 3. FreeBSD 14.4 `arm64` Guest Toolchain & `#374` Jail Feasibility Probe

A disposable KVM overlay (`4G` RAM, `4` vCPU, port `2223`) was booted from the same admitted `FreeBSD-14.4-RELEASE-arm64-aarch64-BASIC-CLOUDINIT-ufs.qcow2`, probed via root SSH, shut down cleanly, and removed (`w2-probe.overlay.qcow2`, `w2-probe-serial.log`, `w2-probe.pid` deleted via Python `os.remove`).

Exact output (`PROBE_RC=0`, `SSH_CONNECTED_SEC=16.2`, duration `19s`):

```text
PRE_DISK_FREE_GIB=84.85
=== UNAME ===
FreeBSD freebsd-bootstrap 14.4-RELEASE FreeBSD 14.4-RELEASE releng/14.4-n273675-a456f852d145 GENERIC arm64
14.4-RELEASE
14.4-RELEASE
14.4-RELEASE
=== HW/MEM/DISK ===
hw.machine_arch: aarch64
hw.ncpu: 4
hw.physmem: 4264517632
Filesystem         Size    Used   Avail Capacity  Mounted on
/dev/gpt/rootfs    4.8G    2.1G    2.3G    48%    /
=== HOST OBSERVATION SYSCTLS ===
7571c443-37db-47e2-8342-777d139898c2
{ sec = 1798535903, usec = 452700 } Tue Dec 29 09:18:23 2026
=== JAIL SYSCTLS ===
security.jail.jailed: 0
security.jail.enforce_statfs: 2
kern.racct.enable: 0
=== TOOLS ===
tool:jail=/usr/sbin/jail
tool:jexec=/usr/sbin/jexec
tool:jls=/usr/sbin/jls
tool:rctl=/usr/bin/rctl
tool:ocijail=MISSING
tool:podman=MISSING
tool:clang=/usr/bin/clang
tool:cc=/usr/bin/cc
tool:ld=/usr/bin/ld
tool:llvm-config=MISSING
tool:rustc=MISSING
tool:cargo=MISSING
tool:git=MISSING
tool:rsync=MISSING
tool:python3=MISSING
tool:pkg=/usr/sbin/pkg
=== LLVM/CLANG ===
FreeBSD clang version 19.1.7 (https://github.com/llvm/llvm-project.git llvmorg-19.1.7-0-gcd708029e0b2)
Target: aarch64-unknown-freebsd14.4
ls: /usr/local/llvm*: No such file or directory
=== PKG STATUS ===
pkg: 2 packages installed
=== JAIL(8) SYSCALL PROBE (NON-ISOLATED path=/, exit 42) ===
in_jail=1 uid=0
jail_exit_code=1
jls_after=jls: jail "w2_probe" not found
=== END PROBE ===

STDERR:
jail: /bin/sh -c echo "in_jail=$(sysctl -n security.jail.jailed) uid=$(id -u)"; exit 42: failed
POST_DISK_FREE_GIB=83.56
```

### `#374` Jail Feasibility Findings (honest assessment)

1. Base jail utilities exist (`/usr/sbin/jail`, `/usr/sbin/jexec`, `/usr/sbin/jls`, `/usr/bin/rctl`), and the `jail(2)` syscall works inside the KVM guest (`in_jail=1 uid=0`, clean teardown `jail "w2_probe" not found`).
2. `host_observation_v2.spl` sysctls (`kern.hostuuid`, `kern.boottime`) return valid non-zero values matching the parser formats.
3. Missing prerequisites in the pristine FreeBSD 14.4 `arm64` image:
   - `ocijail=MISSING` and `podman=MISSING` (must be installed/configured before the OCI/Podman jail route can run).
   - `kern.racct.enable: 0` (RACCT/RCTL accounting is disabled by default; `rctl` metrics require enabling it in `/boot/loader.conf` + reboot).
   - No FreeBSD Simple binary is available here to exercise `jail_runtime_v1.spl` / `simple_container_adapter_v2.spl`.
   - Note: This probe used `path=/` as root solely to test kernel `jail(8)` availability, NOT an isolated rootfs/unmounted-sentinel containment test. Per `doc/08_tracking/todo/simple_container_freebsd_jail_qualification_2026-09-27.md`, a jail command probe cannot close `#374`.
4. **Exit-code caveat observed:** `jail -c ... command=/bin/sh -c '...; exit 42'` returned `jail_exit_code=1` with `jail: ... failed` instead of forwarding child exit code `42`. A live FreeBSD jail provider must capture/propagate the workload's native exit code explicitly rather than assuming `jail(8)` forwards non-zero exit statuses unchanged.

## 4. Per-Bug Status & Source Checks

### `smf_aarch64_elf_relocations_dropped_2026-11-13` — **HELD `verification_pending`**

- Source intact at `fe6bcb225e28`: `src/compiler_rust/compiler/src/linker/object_parser.rs:397-605` contains `map_relocation_type`, `map_aarch64_elf_relocation`, `aarch64_elf_relocations_map_to_arm64_smf_types`, and fail-closed handling for unsupported AArch64 ELF relocations.
- Fixture `test/fixtures/repro/vpclean_ci/smf_sum.spl` confirmed present.
- `primary` criteria (`smf_arm64_seed_compile_exec_and_specs`, `smf_rust_unit_linux_aarch64`) already have valid `pass` receipts on `linux_aarch64` (2026-12-17, 2026-12-22, 2026-12-28).
- Blocker `blk_freebsd_arm64_smf_exec` (`smf_freebsd_arm64_exec`, policy `all_required_routes` on `freebsd_arm64`) **NOT RUN**:
  - Guest lacks `rustc`, `cargo`, `llvm-config`, `llvm23`, `git`, `rsync`, and no prebuilt FreeBSD `arm64` `simple` seed binary exists on the host.
  - `src/compiler_rust` alone is `1.6G`; installing `rust` + `llvm23` + syncing sources + building the Rust seed inside the guest overlay risks exceeding the remaining `~8.56 GiB` headroom above the `75 GiB` disk floor (`POST_DISK_FREE_GIB=83.56`).
- No `pass` receipt added; `blk_freebsd_arm64_smf_exec` preserved; `status` remains `verification_pending`.

### `stage3_scv_inventory_noncanonical_2026_09_20` — **HELD `verification_pending`**

- Source check at `fe6bcb225e28`:
  - `src/compiler/80.driver/scv/compile_source_inventory_core.spl:382-442` implements stable bottom-up natural merge sort `compile_source_inventory_sort_v1` using `compile_source_inventory_identity_cmp_v1`.
  - Note: the comment above `compile_source_inventory_identity_cmp_v1` (`lines 378-381`) still says `Not text '<'/'>='`, while the body (`line 385`) uses `if left == right: 0 elif left < right: -1 else: 1` relying on MIR lowering to `rt_text_cmp_any` (present in `src/compiler/50.mir/_MirLoweringExpr/expr_binary_ops_v1.spl:1453`).
- Blocker `blk_freebsd_cold_readback` **NOT RUN**:
  - Requires a FreeBSD 14.4 `amd64` guest with `32 GB` RAM running Stage 2 bootstrap + Stage 3 cold-init (`SIMPLE_SCV_INVENTORY_COLD_INIT=1`).
  - On this `aarch64` host, FreeBSD `amd64` runs under TCG emulation (not KVM), previously took ~2 h 50 min and 26.3–28.4 GiB compiler RSS, and requires a full `llvm23` + `rust` + Stage 2/3 build tree whose overlay/disk footprint would breach the `75 GiB` disk floor (`~8.56 GiB` headroom remaining).
- No `pass` receipt added; `blk_freebsd_cold_readback` preserved; `status` remains `verification_pending`.

## 5. Temporary Artifacts

- Removed by `--smoke`: `build/freebsd/vm/freebsd-run.overlay.qcow2`, `build/freebsd/vm/qemu-serial.log`.
- Removed by probe cleanup: `build/freebsd/vm/w2-probe.overlay.qcow2`, `build/freebsd/vm/w2-probe-serial.log`, `build/freebsd/vm/w2-probe.pid`.
- `build/freebsd/vm/freebsd-cloudinit-seed.iso` (`378880` bytes) and `build/freebsd/vm/qemu-start.log` (`0` bytes) will be cleaned up with the worktree removal.
