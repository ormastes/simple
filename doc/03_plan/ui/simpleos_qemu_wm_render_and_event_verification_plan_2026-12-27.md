# Carbon SimpleOS QEMU Window Manager Live Rendering & Event-Handling Verification Plan (2026-12-27)

- **Date:** 2026-12-27
- **Worktree & Branch:** `/Users/ormastes/work/rel100-pure-simple-examples` (`work/rel100-simpleos-qemu-wm-render-events`, base `3b1dbaa7a38` on `origin/release/1.0.0`)
- **Target Landing Branch:** `release/1.0.0` (via `pr_landing_agent`)
- **Status:** Grounded Execution Plan (Docs-Only Preflight Complete; Ready for Serialized Build & Live QEMU Execution)
- **Related Authorities:**
  - `doc/03_plan/ui/host_and_simpleos_wm_sosix_zero_diff_unification_plan_2026-12-27.md` (Zero-Diff Single-WM & SOSIX Boundary Plan)
  - `doc/07_guide/ui/gui_guide.md` & `doc/07_guide/ui/icon_guide.md` (Carbon 20+10 Aesthetic, Typography & Glyph Rubric)
  - `scripts/check/check-simpleos-arm64-qmp-input-evidence.shs` & `test/03_system/os/desktop/x86_64_desktop_input_qemu.shs`

> [!IMPORTANT]
> **Why Live QEMU Visual + QMP Verification Is Mandatory:** Visual inspection of the two checked-in SimpleOS framebuffer baselines (`test/09_baselines/simpleos_desktop_framebuffer/desktop_scene.ppm` and `test/09_baselines/simpleos_desktop_with_apps_framebuffer/desktop_with_apps_scene.ppm`) proved that both files are **byte-identical (`sha256: 2280508107563e34...`) `1024x768` images containing only flat colored rectangles — zero text, zero icons, zero dock items, and zero rendered app content**. Only a freshly built SimpleOS desktop ELF booted in live QEMU with a font-populated FAT32 VFS disk, captured via QMP `screendump` (`PPM -> PNG`), visually inspected via `read_file`, and driven via QMP `input-send-event` can prove real SimpleOS WM rendering and event handling.

---

## 1. RAM (`<= 19 GB` Global Cap) & Storage Budget + Enforcement Knobs

### 1.1 Verified Host Environment Snapshot

| Resource / Component | Verified Host Fact (2026-12-27) | Operational Constraint |
|---|---|---|
| **Host Machine** | Apple Silicon macOS (`aarch64-apple-darwin`), `24 GB` physical RAM (`25,769,803,776` bytes) | Native `arm64` host capable of QEMU `-accel hvf` and `-accel tcg` |
| **Mandatory Global RAM Cap** | **`<= 19.0 GB` (`19,922,944 KiB`) combined RSS across ALL local tasks** | Ambient host load measured at **`9.70 GB` RSS** while two sibling native builds were active (`~9.30 GB` remaining headroom, or `~14–15 GB` once sibling builds settle) |
| **Data Volume (`/System/Volumes/Data`)** | **`99%` full (`425 Gi / 460 Gi`, `6.9 GiB` free)** | Zero room for new checkouts (`0 GB` added by reusing `/Users/ormastes/work/rel100-pure-simple-examples`) or multi-GB LLVM source builds |
| **Reclaimable Idle Worktrees** | **`6.1 GB` total** across two already-merged idle worktrees: `rel100-default-nogc-async-mut` (`2.9 GB`) + `rel100-file-to-obj-cleanup` (`3.2 GB`) | Pending explicit user approval before deletion; reclaiming lifts free space from `6.9 GiB` to **`~13.0 GiB`** |
| **Prebuilt Guest Artifacts** | **`0` prebuilt SimpleOS desktop ELFs** currently on disk | Must build kernel ELF + `desktop-fonts` FAT32 disk image within the `<= 19 GB` RAM and `6.9 GiB` disk envelope |

### 1.2 Memory & Disk Enforcement Knobs

All kernel builds, disk-image generation, and QEMU runs on `work/rel100-simpleos-qemu-wm-render-events` MUST export the following deterministic caps and execute **strictly serially** (never overlapping a kernel `native-build` with another `native-build` or a running QEMU VM):

1. **Compiler Worker-Tree Memory Cap (`4 GiB`):**
   - `export SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=4194304`
   - Grounded in `src/app/cli/native_build_main.spl:1859,3902,4412`, `src/app/cli/shard_mem_clamp.spl:825,842,1637,1675`, `src/compiler/80.driver/driver_aot_codegen_pool_v1.spl:247`, and `src/app/cli/file_worker_pool_refusal.spl:189,195,345`. Overrides the default `6 GiB` whole-tree worker+coordinator budget down to `4.0 GiB`.
2. **Bounded Compile Concurrency (`2` threads) & Strict `file -> obj` Mode:**
   - `export SIMPLE_OS_BUILD_JOBS=2` (honored by `os_build_jobs()` in `src/os/_QemuRunner/runner_targets.spl:116-129`, overriding `nproc`/`10`) and pass `--threads 2` on direct `simple native-build` invocations.
   - Keep default `file -> obj` compilation (`0` phased flags; `SIMPLE_ALLOW_PHASED_DEBUG_BUILD` unset).
3. **QEMU Guest Allocation Guard:**
   - `export SIMPLEOS_QEMU_MEM=512M` (for ARM64 primary lane; `2G` max when testing x86_64 secondary lane) and `export SIMPLEOS_QEMU_CPUS=2`.
   - Grounded in `src/os/_QemuRunner/os_build_run.spl:865-868`: without `SIMPLEOS_QEMU_MEM` / `SIMPLEOS_QEMU_CPUS`, `qemu_effective_memory` / `qemu_effective_cpus` can inherit `32G` / `10`-core scenario defaults (`runner_targets.spl:541,722`, `scenario_catalog.spl:541,852`).
4. **Serialized Preflight Gate (`ps -axo rss,comm` + `df -h`):**
   - Before spawning any `native-build` or `qemu-system-*` process, run the POSIX `sh` admission check below; if active sibling builds hold total host RSS above `13.5 GB` (leaving `< 5.5 GB` below the `19.0 GB` ceiling) or free disk drops below `2.5 GiB`, wait or abort cleanly before allocating:

```sh
#!/bin/sh
set -eu
# Preflight RAM (<= 19 GB global ceiling -> require <= 13.5 GB ambient before 4 GiB build)
ambient_rss_kib=$(ps -axo rss= | awk '{ sum += $1 } END { print sum + 0 }')
max_ambient_before_build_kib=14155776   # 13.5 GiB in KiB (13.5 + 4.5 peak <= 18.0 GiB < 19.0 GiB cap)
hard_global_ceiling_kib=19922944        # 19.0 GiB in KiB
free_disk_kib=$(df -Pk /System/Volumes/Data | awk 'NR == 2 { print $4 + 0 }')
min_free_disk_kib=2621440               # 2.5 GiB minimum free floor

printf 'ambient_rss_gib=%.2f free_disk_gib=%.2f\n' \
    "$(awk -v k="$ambient_rss_kib" 'BEGIN { printf "%.2f", k / 1048576 }')" \
    "$(awk -v k="$free_disk_kib" 'BEGIN { printf "%.2f", k / 1048576 }')"

[ "$ambient_rss_kib" -le "$max_ambient_before_build_kib" ] || {
    echo "PREFLIGHT_WAIT: ambient RSS exceeds 13.5 GiB; wait for active sibling builds before starting native-build" >&2
    exit 75
}
[ "$free_disk_kib" -ge "$min_free_disk_kib" ] || {
    echo "PREFLIGHT_DISK_LOW: < 2.5 GiB free on /System/Volumes/Data; request user approval for 6.1 GB idle worktree cleanup" >&2
    exit 76
}
```

### 1.3 Build-Time vs. Runtime RAM & Disk Budget Table

| Phase (Strictly Serialized — Never Concurrent) | Peak Process Tree RSS | Expected Total Host RSS (assuming `~5.0–9.7 GB` ambient) | New Disk Footprint (`build/os/`) | Cleanup / Retention Rule |
|---|---:|---:|---:|---|
| **0. Worktree Reuse** (`/Users/ormastes/work/rel100-pure-simple-examples`) | `0 GB` | `9.70 GB` (current) | **`0.00 GiB`** | Reuses existing worktree checkout |
| **1. FAT32 Font/Theme Disk Build** (`make_os_disk.shs 128 ... arm64 desktop-fonts`) | `~0.15 GB` (`clang -O2 make_os_disk.c` + C writer) | `<= 9.85 GB` | **`0.13 GiB`** (`128 MiB` raw FAT32 image w/ `51.9 MB` pinned fonts) | Reused read-only across all ARM64 QEMU runs |
| **2. ARM64 Desktop Kernel `native-build`** (`gui_entry_desktop_macos_qemu.spl`) | **`<= 4.20 GB`** (`SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=4194304`, `--threads 2`) | **`<= 13.90 GB`** (even at `9.70 GB` ambient; **`<= 10.5 GB`** once sibling builds finish) | **`~0.45–0.90 GiB`** (`native_cache` `.o` files + `~25 MB` ELF) | Gate on `ambient_rss <= 13.5 GB`; prune transient `.tmp` staging after link |
| **3. Live Primary QEMU ARM64 Run + QMP Suite** (`qemu-system-aarch64 -m 512M`) | **`~0.65 GB`** (`512 MiB` guest RAM + QEMU overhead + Python QMP driver) | **`<= 10.35 GB`** | **`~0.04 GiB`** (`8–12` `1024x768` PPMs @ `2.36 MB` + PNGs @ `~0.2 MB` + serial logs) | Delete intermediate `.ppm` files after `sips` PNG conversion & SHA-256 receipt logging |
| **4. Optional Secondary x86_64 Kernel Build + QEMU Run** (`1280x800`, `-m 2G`) | **`<= 4.20 GB`** (build) then **`~2.35 GB`** (QEMU `-m 2G` TCG) | **`<= 13.90 GB`** (build) / **`<= 12.05 GB`** (QEMU) | **`~0.60 GiB`** (shared `build/` cache + `64–128 MiB` disk copy + `1280x800` dumps) | Run ONLY after ARM64 QEMU exits; remove copied scratch `disk.img` on exit |

---

## 2. Exact Build Prerequisite Audit on Apple Silicon macOS

### 2.1 Host Toolchain Inventory (Verified on Disk vs. Default `PATH`)

| Tool / Asset | Default `PATH` Status | Keg-Only / Non-`PATH` Disk Status (Verified!) | Verdict |
|---|---|---|---|
| **QEMU System Emulators** | `qemu-system-aarch64`, `qemu-system-x86_64`, `qemu-system-riscv64` on `PATH` | `/opt/homebrew/share/qemu/edk2-{aarch64,x86_64,riscv}-code.fd` present | **READY (`0` action)** |
| **C Compiler & Linker** | `/usr/bin/clang`, `/opt/homebrew/bin/ld.lld`, `/usr/bin/nm`, `/usr/bin/objdump` on `PATH` | `/opt/homebrew/opt/llvm@23/bin/clang` (`Homebrew clang version 23.1.1`) & `/opt/homebrew/opt/lld@23/bin/ld.lld` present | **READY (`0` action)** |
| **`llvm-objcopy` & LLVM Binutils** | **NOT on default `PATH`** | **ALREADY INSTALLED ON DISK** at `/opt/homebrew/opt/llvm@23/bin/llvm-objcopy` (`257,536` B), `/opt/homebrew/opt/llvm/bin/llvm-objcopy`, and `/opt/homebrew/opt/llvm@18/bin/llvm-objcopy` (alongside `llc`, `opt`, `llvm-nm`, `llvm-ar`, `llvm-as`, `llvm-objdump`, `llvm-config`) | **READY via `PATH` export (`0` `brew install` / `0` GB download!)** |
| **FAT32 & Image Inspection Helpers** | `/opt/homebrew/bin/mdir`, `/opt/homebrew/bin/mtype`, `/opt/homebrew/bin/python3`, `/opt/homebrew/bin/nc`, `/usr/bin/sips`, `/opt/homebrew/bin/gpg` | All on `PATH` | **READY (`0` action)** |
| **Signed `llvmorg-23.1.0-rc2` Source Checkout** | Absent (`SIMPLE_LLVM_23_1_SOURCE_DIR` unset) | No `llvm-project/.git` checkout at tag `561093d94eb7156dea780c1c71a779824ef90e5b` | **NOT needed for direct `native-build`; blocks ONLY the release-attested wrapper script (see §2.3)** |

### 2.2 Can Dec 27 Stage 2 `aarch64-apple-darwin/simple native-build` Build the ARM64 Desktop Kernel Directly?

**YES — with zero external downloads and without needing the signed `llvmorg-23.1.0-rc2` provider**, provided we pass the **macOS entry wrapper** (`gui_entry_desktop_macos_qemu.spl`) and prepend the already-installed `/opt/homebrew/opt/llvm@23/bin` directory to `PATH`. Exact code-path proof:

1. **Why Direct `simple native-build` Does NOT Require `llvm-objcopy` for ARM64 Kernel Linking:**
   - When `--target aarch64-unknown-none` and `-o build/os/simpleos_arm64_desktop_engine2d.elf` are passed, `orchestrator_link_llvm_native_with_receipt_v2` (`src/compiler/70.backend/backend/llvm_native_link_orchestrator.spl:354-359`) matches `is_simpleos_arm64_link(output)` (`src/compiler/70.backend/backend/simpleos_native_symbols.spl:49-53`) and dispatches to **`link_simpleos_arm64`** (`src/compiler/70.backend/backend/simpleos_native_linkers.spl:163-241`).
   - It does **not** fall through to generic `link_baremetal_native_v1` (`llvm_native_link_orchestrator.spl:373-378` -> `src/compiler/70.backend/backend/baremetal_native_link.spl:405`, which is the path that errors with `"llvm-nm and llvm-objcopy are required for freestanding runtime symbol binding"`).
   - Inside `link_simpleos_arm64` (`simpleos_native_linkers.spl:166-180`), `compile_simpleos_arm64` (`simpleos_native_symbols.spl:336-349`) compiles the four committed ARM64 boot sources (`examples/09_embedded/simple_os/arch/arm64/boot/{crt0.S,baremetal_stubs.c,scheduler_runtime_owner.c,value_runtime_owner.c}`) via `clang -target aarch64-unknown-none-elf -c -ffreestanding -nostdlib -fno-pie ...`.
   - Next, `simpleos_check_no_fabricated_rt_stubs` (`src/compiler/70.backend/backend/simpleos_native_guards.spl:147-249`) disassembles `real_objects` via `find_objdump_portable()` (`src/compiler/70.backend/backend/llvm_capability.spl:256-278`, which explicitly probes `/opt/homebrew/opt/llvm@23/bin/llvm-objdump` on macOS at line `262`!) and scans symbols via `nm` / `find_nm_portable()` (`llvm_capability.spl:212-227`, probing `/opt/homebrew/opt/llvm@23/bin/llvm-nm` at line `219`).
   - Finally, `link_simpleos_arm64` resolves `simpleos_spl_start_symbol` + `simpleos_qualified_to_bare_defsyms` (`simpleos_native_linkers.spl:204-213`) and links the ELF64 image directly via `ld.lld -T examples/09_embedded/simple_os/arch/arm64/linker.ld` (`simpleos_native_linkers.spl:203,231`), which QEMU `qemu-system-aarch64 -kernel` boots directly without any `llvm-objcopy -O binary` step (`ensure_arm_fs_exec_kernel_binary` in `src/os/_QemuRunner/scenario_exec.spl:291-293` runs `llvm-objcopy -O binary` **only** for `arm64-virtio-fat32-smf` / `arm64-compiler-filesystem`, returning `true` immediately for desktop targets).
   - Furthermore, for x86_64 `-kernel` ELF32 Multiboot wrapping (`_ensure_elf32_multiboot_wrapper` in `src/os/_QemuRunner/os_build_run.spl:317-370`) or `--backend llvm` (`llc`/`clang` IR compilation in `src/compiler/70.backend/backend/llvm_backend_tools.spl:315-395`), prepending `PATH="/opt/homebrew/opt/llvm@23/bin:/opt/homebrew/opt/lld@23/bin:$PATH"` exposes the already-installed `llvm-objcopy`, `llc`, `opt`, `llvm-nm`, `llvm-ar`, and `clang-23` immediately.

2. **Critical Grounding Discovery — `gui_entry_desktop.spl` Has NO `spl_start()`; macOS Must Build `gui_entry_desktop_macos_qemu.spl`:**
   - `examples/09_embedded/simple_os/arch/arm64/boot/crt0.S:222` calls `bl _c_start`, and `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c:1915,1959-1965` declares `extern void spl_start(void) __attribute__((weak));` and prints `[BOOT] No spl_start() found (weak symbol)` if `spl_start` is absent.
   - `examples/09_embedded/simple_os/arch/arm64/gui_entry_desktop.spl:179` defines **`pub fn gui_entry_desktop_start(...)`** and **contains no `fn spl_start()` anywhere in lines `1–688`**.
   - Instead, **`examples/09_embedded/simple_os/arch/arm64/gui_entry_desktop_macos_qemu.spl:4-10`** is the canonical macOS entry wrapper (already used by `scripts/check/check-simpleos-qemu-host-gpu-2d.shs:2995-3002`), defining `fn spl_start()` and `fn __spl_start()` to call:
     `gui_entry_desktop_start(0x5F800000u64, SIMPLEOS_HOST_GPU_BACKEND_METAL, false)`
   - Because `backend_required` is `false` (`gui_entry_desktop_macos_qemu.spl:7`), when QEMU runs standalone without a host-GPU shared-memory daemon (`host_gpu_base == 0u64` in `gui_entry_desktop.spl:278-287`), `Engine2dWmFrameExecutor.create(engine, framebuffer, 0, 0, baremetal_simd_fill_enabled())` executes the pure-Simple Engine2D + ARM64 NEON SIMD software scanout path directly into `ramfb`!
   - *(Tracked Defect D1 for Wave 1 fix: `src/os/_QemuRunner/runner_targets.spl:569` and `scripts/check/build-simpleos-arm64-desktop-engine2d-attested.shs:39` still list `gui_entry_desktop.spl` as `entry`, which leaves `spl_start` unbound unless `gui_entry_desktop.spl` exports a default `spl_start()` or the target entry points to the platform wrapper.)*

### 2.3 Why `build-simpleos-arm64-desktop-engine2d-attested.shs` Fails Closed Today (and How Verification Proceeds)

Running `scripts/check/build-simpleos-arm64-desktop-engine2d-attested.shs` or `scripts/check/check-simpleos-arm64-qmp-input-evidence.shs` verbatim on this host will **fail closed before building or booting QEMU** for four specific reasons in the script source:

1. **Signed `llvmorg-23.1.0-rc2` Git Checkout Requirement (`build-simpleos-arm64-desktop-engine2d-attested.shs:82-92` & `scripts/setup/build-llvm-23-1-provider.shs:9-10,166-177`):** `attest_authenticated_llvm_23_1_builder` requires `SIMPLE_LLVM_23_1_SOURCE_DIR/.git` checked out at GPG-signed tag `llvmorg-23.1.0-rc2` (`561093d94eb7156dea780c1c71a779824ef90e5b`). Cloning and building LLVM from source requires `~15–30 GiB` disk — physically impossible on `6.9 GiB` free disk.
2. **Exact `23.1.0` Patch-Version Regex Rejects Homebrew `23.1.1` (`scripts/setup/build-llvm-23-1-provider.shs:229-244`):** `validate_provider` greps for `clang version 23\.1\.0([^0-9]|$)`, whereas `/opt/homebrew/opt/llvm@23/bin/clang --version` reports `Homebrew clang version 23.1.1`.
3. **Stage 3 Provenance & Pinned Compiler Receipt (`build-simpleos-arm64-desktop-engine2d-attested.shs:291-383,399-440`):** Requires `bin/release/aarch64-apple-darwin-macho/simple` (or `SIMPLEOS_ARM64_ATTESTED_COMPILER`), `SIMPLEOS_ARM64_COMPILER_RECEIPT` (`simpleos-arm64-compiler-receipt-v1`), and `SIMPLEOS_ARM64_STAGE3_PROVENANCE` (`bootstrap_stage3_verify_manifest`), which a Dec 27 Stage 2 compiler binary does not carry.
4. **Clean Worktree Freeze (`build-simpleos-arm64-desktop-engine2d-attested.shs:446-452`, `check-simpleos-arm64-qmp-input-evidence.shs:433-446`):** Rejects any modified guest source file during iterative debugging.

**Execution Strategy:** Use the **Direct Stage 2 `simple native-build` + `make_os_disk.shs` + Live QEMU QMP Harness** (modeled directly on `check-simpleos-qemu-host-gpu-2d.shs:2995-3002` and the Python QMP correlator in `check-simpleos-arm64-qmp-input-evidence.shs:523-1140`) for fast, truthful live QEMU visual + event verification and bug-fixing within `<= 19 GB` RSS and `6.9 GiB` disk:

```sh
# Step A: Build read-only 128 MiB FAT32 desktop-fonts VFS image (once; ~0.13 GiB)
PATH="/opt/homebrew/opt/llvm@23/bin:/opt/homebrew/opt/lld@23/bin:$PATH" \
    sh scripts/os/make_os_disk.shs 128 build/os/fat32-arm64-desktop.img "" arm64 desktop-fonts

# Step B: Prepare generated log config & build ARM64 desktop ELF via Stage 2 simple
mkdir -p build/os/generated/generated
printf 'val SIMPLEOS_LOG_COMPILED: bool = false\nfn simpleos_log_compile_enabled() -> bool:\n    SIMPLEOS_LOG_COMPILED\nfn simpleos_log_compile_mode_name() -> text:\n    "off"\n' \
    > build/os/generated/generated/simpleos_log_config.spl

PATH="/opt/homebrew/opt/llvm@23/bin:/opt/homebrew/opt/lld@23/bin:$PATH" \
SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=4194304 \
SIMPLE_OS_BUILD_JOBS=2 \
SIMPLE_BOOTSTRAP=1 \
SIMPLE_ALLOW_FREESTANDING_STUBS=1 \
SIMPLE_NO_STUB_FALLBACK=1 \
SIMPLE_OS_LOG_MODE=off \
SIMPLE_LIB="$PWD/src" \
    "$STAGE2_SIMPLE" native-build \
    --source build/os/generated \
    --source src/os \
    --source src/lib \
    --source examples/09_embedded/simple_os \
    --backend cranelift \
    --opt-level=aggressive \
    --threads 2 \
    --log off \
    --timeout 870 \
    --entry-closure \
    --entry examples/09_embedded/simple_os/arch/arm64/gui_entry_desktop_macos_qemu.spl \
    --target aarch64-unknown-none \
    -o build/os/simpleos_arm64_desktop_engine2d.elf \
    --linker-script examples/09_embedded/simple_os/arch/arm64/linker.ld
rm -f build/os/generated/generated/simpleos_log_config.spl
```
*(If Cranelift rejects any ARM64 freestanding construct in `gui_entry_desktop_macos_qemu.spl`, switch `--backend cranelift` to `--backend llvm` using `/opt/homebrew/opt/llvm@23/bin/{clang,llc}` already on the prepended `PATH`.)*

---

## 3. Target Architecture Selection

### 3.1 Primary Target: `qemu-system-aarch64` (Native Apple Silicon ISA)

- **Why Primary:** Matches the host `aarch64` ISA (`-accel hvf -cpu host` for near-native speed, or `-accel tcg -cpu cortex-a72` deterministic fallback), allocates only **`512 MiB` guest RAM** (`~0.65 GB` host RSS), uses a compact **`1024x768` (`3.0 MiB`) `ramfb` scanout** (`src/os/kernel/arch/arm64/ramfb.spl:16-18`), emits per-frame BGRA8888 scanout checksums (`[ramfb-visual-commit]`, `gui_entry_desktop.spl:130-177`), and boots three initial windows (`Terminal`, `Editor`, `Finder`) plus the full 6-pin Dock/Taskbar immediately.
- **Grounded VirtIO Input Device Contract (`virtio-mouse-device` vs. `virtio-tablet-device`):**
  - Inspection of `src/os/compositor/arm64_virtio_input_backend.spl:250-264` shows that `Arm64VirtioInputBackend.feed_raw_event` currently decodes **`EV_KEY`** (`BTN_LEFT`/`BTN_RIGHT`/`BTN_MIDDLE`) and **`EV_REL`** (`REL_X`/`REL_Y`/`REL_WHEEL`) + `EV_SYN`/`SYN_REPORT`, and **does not yet decode `EV_ABS` (`ABS_X`/`ABS_Y`)** emitted by `virtio-tablet-device`.
  - Furthermore, `arm64_virtio_input_init()` (`gui_entry_desktop.spl:242-243`, `check-simpleos-arm64-qmp-input-evidence.shs:504-505`) requires both keyboard + relative pointer VirtIO-MMIO producers (`VIRTIO_INPUT_REQUIRED_READY_MASK = 3u32`).
  - Therefore:
    - **Automated QMP Verification Command** MUST attach `-device virtio-keyboard-device -device virtio-mouse-device` (so QMP `input-send-event` `rel` motions and `btn`/`key` events correlate 1-to-1).
    - **Interactive `-display cocoa` Mode** may additionally attach `-device virtio-tablet-device` **only after** (or alongside `-device virtio-mouse-device`) adding `EV_ABS` (`0..32767 -> screen_width/screen_height`) support in `Arm64VirtioInputBackend.feed_raw_event` (tracked as optional UX enhancement D3).
- **Canonical Primary QEMU Launch Command:**

```sh
qemu-system-aarch64 \
    -no-user-config \
    -machine virt \
    -accel hvf -cpu host \
    -m 512M -smp 2 \
    -serial "file:$EVIDENCE_DIR/serial.log" \
    -display none \
    -monitor none \
    -net none \
    -no-reboot \
    -kernel build/os/simpleos_arm64_desktop_engine2d.elf \
    -device ramfb \
    -device virtio-keyboard-device \
    -device virtio-mouse-device \
    -global virtio-mmio.force-legacy=false \
    -drive "file=build/os/fat32-arm64-desktop.img,if=none,id=armdesktop,format=raw,readonly=on" \
    -device virtio-blk-device,drive=armdesktop \
    -qmp "unix:$EVIDENCE_DIR/qmp.sock,server=on,wait=off"
```
*(For live on-screen window inspection by the user, replace `-display none` with `-display cocoa`; if `-accel hvf` traps on `fw_cfg` DMA in the local QEMU build, switch `-accel hvf -cpu host` to `-accel tcg -cpu cortex-a72`.)*

### 3.2 Secondary Target: `qemu-system-x86_64` (`1280x800` BGA + PS/2 Parity Check)

- **Why Secondary & Why `1280x800` Is Mandatory:**
  - `examples/09_embedded/simple_os/arch/x86_64/gui_entry_desktop.spl:371-373` hardcodes `framebuffer_width: u32 = 3840` and `framebuffer_height: u32 = 2160` (`33.18 MB` per ARGB8888 frame).
  - As documented in `test/03_system/os/desktop/x86_64_desktop_input_qemu.shs:16-19,42`, at `3840x2160` the freestanding x86_64 bump heap **runs out of memory after ~5 rendered frames** (`[PANIC] heap exhausted`).
  - Patching a temporary build copy (`gui_entry_desktop_1280x800.spl`, removed immediately after `native-build`) to **`1280x800`** drops the scanout to **`4.09 MB` per frame (8.1x smaller)**, fits comfortably inside `-m 2G` (`total_memory = 0x80000000` in `x86_64/gui_entry_desktop.spl:359`), exercises the full PS/2 interrupt input queue + NVMe FAT32 VFS + taskbar-clock `Noto Sans Mono` glyph path (`x86_64/gui_entry_desktop.spl:544-592`), and keeps QEMU TCG host RSS around `~2.35 GB`.
- **Secondary QEMU Launch Shape:**
  - Wrap ELF64 output with `/opt/homebrew/opt/llvm@23/bin/llvm-objcopy -O elf32-i386` (for `-kernel` Multiboot1, `os_build_run.spl:317-351`) or boot via `/opt/homebrew/share/qemu/edk2-x86_64-code.fd` UEFI image (`x86_64_desktop_input_qemu.shs:68-76`), with `-machine q35 -accel tcg -cpu max -m 2G -smp 2 -vga std -global VGA.vgamem_mb=64 -display none -qmp unix:$EVIDENCE_DIR/x64-qmp.sock,server=on,wait=off -serial file:$EVIDENCE_DIR/x64-serial.log`.

---

## 4. Live Rendering Verification Matrix

Every QMP `screendump` (`*.ppm`) MUST be converted to PNG via macOS `/usr/bin/sips` (`sips -s format png "$PPM" --out "$PNG"`) and **visually inspected with `read_file`** (`MediaResolution: "high"`), alongside programmatic pixel/checksum checks. Passing serial logs alone is **never** sufficient.

| Gate ID | Visual / Provenance Surface | Exact Serial & Pixel Proof Required | Visual Inspection Criteria (`read_file` on PNG) | Explicit Fail Condition |
|---|---|---|---|---|
| **R1** | **Boot, Font, Theme & Scanout Provenance** | Serial contains `[WM] ramfb configured successfully via fw_cfg DMA`, `[theme-evidence] id=...`, `[desktop-gui-arm64] font registered source=virtio-fat32`, `[engine2d-simd] arch=aarch64 isa=neon enabled=1 ... scalar_parity=bit-exact`, `[desktop-gui] first-frame-rendered`, `[desktop-gui-arm64] desktop-ready revision=R`, and `[ramfb-visual-commit] input_seq=0 ... width=1024 height=768 ... status=success`. Host BGRA8888 SHA-256 of `boot.ppm` equals guest `checksum` (`check-simpleos-arm64-qmp-input-evidence.shs:618-625,998-1000`). | Full `1024x768` desktop frame with zero black scanout, zero pitch/stride tearing, and >1,000 distinct RGB colors. | Black/uniform screen, `font unavailable fallback=bitmap`, missing SIMD receipt, or guest/host checksum mismatch. |
| **R2** | **Wallpaper / Desktop Background** | Non-uniform or theme-authored desktop canvas pixels outside window and bar bounds (`SharedWmScene.background`, `shell_runtime_methods.spl:450`). | Clean Carbon theme background/gradient (`liquid_light` / generated Aetheric snapshot or `/THEME.CSS` override) without uninitialized memory noise. | Raw solid `#000000` background or memory garbage stripes. |
| **R3** | **Top Menu Bar / System Chrome** | Non-background pixel band in top reserved work area (`0 <= y < work_area_top()`, `WM_WORK_AREA_TOP_BASE = 44` / theme chrome layout, `compositor.spl:587-593`). | Distinct top system bar / command lane with crisp horizontal separation, legible menu/system title text, and right-hand status/notification affordance. | Missing top bar, clipped/garbled glyphs, or windows overlapping reserved top bar at boot. |
| **R4** | **Bottom Dock / Taskbar & Clock** | Non-background dock/taskbar region in `H - work_area_bottom() <= y < H` (`WM_WORK_AREA_TASKBAR_BASE = 56`, `compositor.spl:595-598`) reflecting 6 pinned apps + 3 running windows + tray clock (`00:00`, `shell.spl:413-429`, `shell_runtime_methods.spl:452-474`). | Visible dock/taskbar pill or bar at bottom of `1024x768` frame showing distinct app launcher slots/icons (`Hello World`, `Terminal`, `Simple Browser`, `Apps`, `Calculator`, `File Manager`), running indicators, and legible `00:00` clock text. | Empty flat rectangle bar with no icons/labels/clock (like stale baseline `2280508107563e34...`). |
| **R5** | **Window Chrome, Shadows & Titlebars** | 3 materialized surfaces on ARM64 boot (`Terminal` `60,60 420x260`, `Editor` focused `300,160 600x360` after 2-tick showcase resize, `Finder` `540,300 360x240`, `gui_entry_desktop.spl:250-358`). | Distinct active (`Editor`) vs. inactive (`Terminal`, `Finder`) window chrome, soft elevation/drop shadows, visible close/minimize/maximize titlebar buttons (`_compositor_chrome_button_at`), and crisp window title strings (`Terminal`, `Editor`, `Finder`). | Flat unbordered colored boxes without titlebars, buttons, or title text (`2280508107563e34...` regression). |
| **R6** | **Legible App Content & Cursor** | `Noto Sans Mono` (`sha256: 2cb2adb3...`) loaded from FAT32 VFS and rasterized through `Simple Web -> Simple 2D` (`runtime_content_frames`, `shell_runtime_methods.spl:341-430`) + `12x19` arrow cursor (`gui_entry_desktop.spl:104-119,383`). | Inside `Terminal`: legible `SimpleOS Terminal v0.1`, `simple$ uname -m`, `aarch64`. Inside `Editor`: numbered lines `1: fn main():`, `2: val x = 42`. Inside `Finder`: `Files: /` and `Desktop | Documents | Downloads | THEME.CSS`. Visible white/outlined arrow cursor at `(512, 384)`. | Blank client areas, raw HTML tags printed unparsed, unreadable tofu/blocks, or missing cursor. |
| **R7** | **Side-by-Side Parity vs. Host WM (`wm_desktop_live`)** | Visual rubric comparison against Host WM (`src/app/liquid_showcase/wm_desktop_live.spl` and unified SOSIX WM contract in `doc/03_plan/ui/host_and_simpleos_wm_sosix_zero_diff_unification_plan_2026-12-27.md`) + `doc/07_guide/ui/gui_guide.md` & `icon_guide.md`. | Document side-by-side comparison table covering: (a) top bar & dock geometry, (b) glass/material surface tokens, (c) traffic-light/chrome controls, (d) `Noto Sans` / `Noto Sans Mono` typography contrast, and (e) app client layout. | Undocumented visual regressions or silent divergence from Carbon GUI/Icon Guide standards. |

---

## 5. Live Event-Handling Verification Matrix

All live input tests enforce **one logical QMP event sequence in flight at a time** (`inject_and_wait` discipline from `scripts/check/check-simpleos-arm64-qmp-input-evidence.shs:810-835`):
1. Record serial byte watermark + capture `before_<step>.ppm` (via QMP `screendump`).
2. Inject QMP `input-send-event` over `$EVIDENCE_DIR/qmp.sock`.
3. Wait for correlated guest serial receipts (`input_seq=N` -> `[wm-*-poll]` -> `[wm-*-state]` -> `[wm-*-frame]` -> `[ramfb-visual-commit] input_seq=N ... status=success`).
4. Capture `after_<step>.ppm`, verify `sha256(after) != sha256(before)` + guest BGRA8888 checksum match + expected pixel-diff bounding box `(changed_pixels, x0..x1, y0..y1)`, convert to `after_<step>.png`, and inspect via `read_file`.

| Event ID | Interaction Under Test | QMP `input-send-event` Payload | Required Guest Serial Markers | Before/After Screendump Pixel Diff & Visual Proof |
|---|---|---|---|---|
| **E1** | **Pointer Move -> Cursor / Hover Delta** | `rel` `x: -40`, `y: -50` (moves cursor from `(512, 384)` to `(472, 334)`) | `[virtio-input-device] input_seq=N device=pointer type=2 code=0 value=-40` & `code=1 value=-50`; `[wm-pointer-poll] source=poll input_seq=N x=472 y=334 button_code=0 kind_code=3`; `[wm-perf] ... path=cursor-only-12x19`; `[ramfb-visual-commit] input_seq=N ... status=success` | `after_e1.ppm != before_e1.ppm`; `0 < changed_pixels <= 456` (`2 * 12 * 19`), bounding box strictly within `(472..524, 334..403)`; cursor visibly shifted up-left with clean background restoration at `(512, 384)`. |
| **E2** | **Left-Click Dock / Launcher -> App Window Opens** | `rel` delta from current `(PX, PY)` to Dock `Calculator` icon center (`y = 744` on `1024x768`, pin slot 5 of 6: `Calculator`), then `btn left down=true`, `btn left down=false` | `[wm-pointer-poll] ... button_code=1 kind_code=1`; `command=launcher_launch` / `opened built-in primitive tool: Calculator` (`shell_input_methods.spl:16-28,542-549`); `[wm-pointer-frame]`; `[ramfb-visual-commit]` | `after_e2.ppm != before_e2.ppm`; large pixel diff covering new `Calculator` window at `(180, 110, 300x260)` + taskbar running state; `after_e2.png` visually shows focused `Calculator` window with keypad & display. |
| **E3** | **Click Unfocused Window -> Focus Raise & Z-Order Change** | `rel` delta to visible unfocused `Terminal` (`(100, 100)`, outside `Calculator` `180..480, 110..370` and `Editor` `300..900, 160..520`), then `btn left down=true`, `btn left down=false` | `[wm-pointer-poll] ... x=100 y=100 button_code=1 kind_code=1`; `[wm-pointer-state] input_seq=N focused_idx=<top_idx>` (focused surface becomes `Terminal`); `[ramfb-visual-commit]` | `after_e3.ppm != before_e3.ppm`; overlapping region `(180..480, 110..320)` switches from `Calculator`/`Editor` pixels to raised `Terminal` pixels; `Terminal` titlebar renders active chrome while prior window switches to inactive chrome. |
| **E4** | **Titlebar Drag -> Window Moves (Drag-Delta Pixel Proof)** | `rel` delta to focused `Terminal` titlebar drag bar (`(200, 74)`), `btn left down=true` (`kind_code=1` -> `window_drag_begin`), `rel` `x: +64, y: +36` (`kind_code=4` drag), `btn left down=false` (`kind_code=2`) | `[wm-pointer-poll] ... kind_code=1` -> `kind_code=4` -> `kind_code=2`; `[wm-pointer-frame]` with incremented `rendered_revision` & `frame_id`; `[ramfb-visual-commit]` | `after_e4.ppm != before_e4.ppm`; `Terminal` window origin visually shifts from `(60, 60)` to `(124, 96)` in `after_e4.png` with exposed desktop/background cleanly repainted in `(60..124, 60..320)` and zero ghost borders. *(Directly tests `gui_entry_desktop.spl:394,413,564,581-606` drag-commit loop!)* |
| **E5** | **Keyboard Input -> `[wm-key-received]` + Visible Text Pixel Diff** | With `Terminal` (or `Calculator` / `Editor`) focused and `wm_key_log_enable()` armed (see §6 D2), inject QMP `key` press+release for `qcode: "h"`, `"e"`, `"l"`, `"p"`, `"ret"` (or `"5"` in `Calculator`) | `[virtio-input-device] input_seq=N device=keyboard type=1 code=<evdev> value=1`; `[wm-key-poll] ... edge=press`; `[wm-key-received] window=<wid> text=<ch>` (`shell_input_methods.spl:702-703`); `[wm-key-state] ... changed=true`; `[wm-key-frame]`; `[ramfb-visual-commit]` | `after_e5.ppm != before_e5.ppm`; pixel diff bounding box lies **strictly inside** focused window's client content rect (`x86_64_desktop_input_qemu.shs:206-213`); `after_e5.png` visibly displays typed characters / command output inside `Terminal` (or digit `5` in `Calculator`). |
| **E6** | **Minimize / Maximize / Restore / Close Lifecycle** | (a) Press `qcode: "f11"` (evdev `87`) -> maximize focused window; (b) Press `qcode: "f11"` again -> restore geometry; (c) Click titlebar `minimize` button (`_compositor_chrome_button_at`, `compositor.spl:159-172`) -> window minimizes, click taskbar item to restore; (d) Click titlebar `close` button (or `alt` + `f4`, evdev `62`) -> window closes | Correlated `[wm-key-frame]` / `[wm-pointer-frame]` + `[ramfb-visual-commit]` on every transition; focus transfers cleanly to next topmost visible window on minimize/close; **zero** `[desktop-gui-arm64] fatal`, `FAULT @`, or `PANIC` lines | Four distinct PNG captures (`e6_max.png`, `e6_restore.png`, `e6_min.png`, `e6_close.png`) verified via `read_file`: (a) fills work area between top bar and dock, (b) returns to exact pre-maximize rect, (c) disappears from workspace while remaining on taskbar, (d) removed from both workspace and taskbar with desktop responsive afterward. |

> [!NOTE]
> **Grounded ARM64 Keyboard Routing Nuance (`gui_entry_desktop.spl:121-128,458-476`):** When `Terminal`, `Editor`, or `Calculator` is focused (`_arm64_focused_is_text_tool == true`), unmodified letter keys (`m`, `w`, `r`, `q`) are routed as text input (`tool_key_char`) into the focused app rather than triggering single-key `WmAction.{Minimize,Close,Restore,Quit}`. Therefore **E6** uses **`F11`** (maximize/restore), **`Alt+F4`** (close), and **titlebar chrome button clicks** (`minimize` / `maximize` / `close`), which work deterministically regardless of whether a text tool is focused.

---

## 6. Defect Fix, Regression Test & Landing Protocol

### 6.1 Pre-Identified Candidate Defects from Source Inspection (Triage in Execution Wave 1)

1. **D1 — ARM64 Desktop Target `spl_start` Entry Binding (`src/os/_QemuRunner/runner_targets.spl:569`, `examples/09_embedded/simple_os/arch/arm64/gui_entry_desktop.spl:179`):**
   - `gui_entry_desktop.spl` defines `pub fn gui_entry_desktop_start(...)` without `fn spl_start()`, whereas `crt0.S:222` -> `baremetal_stubs.c:1959` invokes `spl_start()`. Verify `gui_entry_desktop_macos_qemu.spl` boots cleanly and, if `os build --scenario=arm64-desktop-engine2d` is broken by missing `spl_start`, add a default `spl_start()` entrypoint or wire host-appropriate wrapper selection without breaking Linux/Vulkan callers (`gui_entry_desktop_linux_qemu.spl`).
2. **D2 — `[wm-key-received]` Serial Receipt Disabled by Default (`src/os/desktop/_DesktopShell/shell_input_methods.spl:702-703`, `examples/09_embedded/simple_os/arch/arm64/gui_entry_desktop.spl`):**
   - `handle_focused_tool_key` prints `[wm-key-received] window={surface.id} text={ch}` only when `wm_key_log_enabled()` (`os.services.wm.wm_service_protocol`) is true (which `x86_64_desktop_input_qemu.shs:48` patches via `sed`, and ARM64 never enables). Enable `wm_key_log_enable()` cleanly for the desktop verification lane (or emit `[wm-key-received]` unconditionally on key-to-tool delivery, since keystrokes occur at human/QMP rates, unlike `100 Hz` pointer moves).
3. **D3 — ARM64 Pointer Drag & Chrome Button Hit-Testing Live Audit (`gui_entry_desktop.spl:394,413,564,581-606`, `compositor.spl:159-172`):**
   - During **E4** (titlebar drag) and **E6** (chrome button clicks), verify that `shell.handle_pending_wm_pointer_step()` mutates `shell.compositor.dragging = true` on `kind_code=1` and that subsequent `kind_code=4` (`rel` motion while `BTN_LEFT` held) updates `surface.x`/`surface.y`, increments `runtime_scene_revision()`, and takes the full `shell.render_baremetal_frame(wm_frame_executor)` branch rather than `cursor_only_hover`. Fix any copy-commit loss or theme-button hit-box offset in `src/os/compositor/` or `gui_entry_desktop.spl`.
4. **D4 — Stale `1024x768` Flat-Rectangle Framebuffer Baselines (`test/09_baselines/simpleos_desktop*_framebuffer/*.ppm`) & `x86_64` 4K Bump-Heap Exhaustion (`x86_64/gui_entry_desktop.spl:371-372`):**
   - Replace or supersede stale `2280508107563e34...` flat-box baselines with real font-rendered Engine2D captures once **R1–R7** pass, and keep x86_64 QEMU verification at `1280x800` until freestanding frame-buffer arena reuse eliminates the 4K 5-frame bump-heap OOM.

### 6.2 Fix, Regression & Verification Discipline

- **Single-WM / SOSIX Alignment:** Keep fixes inside shared `src/os/compositor/`, `src/os/desktop/`, or thin `examples/09_embedded/simple_os/arch/*` entry adapters (`0` forked WM files, aligned with `doc/03_plan/ui/host_and_simpleos_wm_sosix_zero_diff_unification_plan_2026-12-27.md`).
- **Bounded Iteration Cap (`<= 6` Cycles):** Each defect fix must rebuild under the §1.2 RAM/disk gate, re-run the failing live QEMU QMP step, visually confirm the new PNG via `read_file`, and add a focused unit or system regression test (`test/01_unit/os/compositor/...` or `test/03_system/os/desktop/...`). Do not re-run already-passing green checks on a loop.

### 6.3 Mandatory Pre-Landing Audits & `release/1.0.0` Landing Protocol

Before landing `work/rel100-simpleos-qemu-wm-render-events` onto `release/1.0.0`:

1. **Mandatory Repo Guards (all must exit `0`):**
   - `sh scripts/audit/phased-build-guard.shs` (enforces default `file -> obj` invariant; blocks unauthorized phased flags)
   - `sh scripts/audit/direct-env-runtime-guard.shs --working`
   - `sh scripts/audit/direct-env-runtime-guard.shs --staged`
   - `sh scripts/build/build-carbon-libs.shs --plan`
   - `sh -n <modified_script.shs>` (and `bash -n` / `dash -n` if available; strict POSIX `sh` only)
   - `find doc/06_spec -name '*_spec.spl' | wc -l` -> must print **`0`**
2. **PR Landing via `pr_landing_agent`:**
   - Remove transient `build/os/*.ppm` / scratch disk copies so worktree `git status` contains only intentional tracked changes.
   - Commit on `work/rel100-simpleos-qemu-wm-render-events`, push `origin work/rel100-simpleos-qemu-wm-render-events`, open a non-draft PR targeting **`release/1.0.0`**, perform exact-head `gh pr diff` review (`0` P0/P1 findings), post the live QEMU render + QMP event verification summary (`R1–R7` & `E1–E6` SHA-256 + visual receipts) as a PR review comment, and land onto `release/1.0.0` via `pr_landing_agent` (deleting remote `work/rel100-simpleos-qemu-wm-render-events` post-merge).

---

## 7. End-to-End Execution & Verification Flowchart

```mermaid
flowchart TD
    P0["Preflight Gate (ps -axo rss + df -Pk): Ambient RSS <= 13.5 GiB & Free Disk >= 2.5 GiB"]
    P0 -->|"Disk < 2.5 GiB"| U1["Request User Approval: Delete 6.1 GB Merged Idle Worktrees"]
    U1 --> P0
    P0 -->|"Ambient RSS > 13.5 GiB"| W1["Wait for Active Sibling Native Builds (Global Ceiling <= 19.0 GB RSS)"]
    W1 --> P0
    P0 -->|"Admitted"| B1["Export PATH=/opt/homebrew/opt/llvm@23/bin:/opt/homebrew/opt/lld@23/bin:$PATH"]
    B1 --> B2["Build 128 MiB FAT32 Font/Theme Disk (make_os_disk.shs arm64 desktop-fonts)"]
    B2 --> B3["Serialized ARM64 Kernel Build (Stage 2 simple native-build, Budget=4 GiB, Threads=2, Entry=gui_entry_desktop_macos_qemu.spl)"]
    B3 --> Q1["Boot Primary QEMU ARM64 (-machine virt, 512M RAM, ramfb 1024x768, virtio-keyboard + virtio-mouse, QMP unix socket)"]
    Q1 --> R0["Render Gate R1-R7: Await desktop-ready + ramfb-visual-commit -> QMP screendump -> sips PNG -> read_file Visual Audit"]
    R0 -->|"Flat Boxes / Missing Glyphs / Checksum Mismatch"| F1["Root-Cause Fix on work/rel100-simpleos-qemu-wm-render-events (<= 6 Cycles)"]
    R0 -->|"R1-R7 Visual + Parity PASS"| E0["Live QMP Event Matrix E1-E6 (Move, Dock Launch, Focus Raise, Titlebar Drag, Typing, Min/Max/Restore/Close)"]
    E0 -->|"Missing Receipt / Zero Pixel Delta / Fault"| F1
    F1 --> P0
    E0 -->|"E1-E6 Correlated PASS"| X1["Secondary x86_64 1280x800 QEMU Parity Smoke (Avoids 3840x2160 5-Frame Bump-Heap OOM)"]
    X1 -->|"Defect Found"| F1
    X1 -->|"PASS"| G1["Mandatory Audits: phased-build-guard.shs + direct-env-runtime-guard.shs + build-carbon-libs.shs --plan + spec layout == 0"]
    G1 --> L1["Land on release/1.0.0 via pr_landing_agent with R1-R7 & E1-E6 Receipts"]
```

---

## 8. Exact User Help Checklist

Only the items below genuinely require user approval or interactive participation; **no toolchain installation (`brew install llvm`) is needed** to start building and verifying SimpleOS in QEMU:

- [ ] **1. Approval to Reclaim `6.1 GB` from Two Already-Merged Idle Worktrees (Recommended Before Build):**
  - `/System/Volumes/Data` has only **`6.9 GiB` free (`99%` full)**. Deleting the two already-merged idle worktrees — `/Users/ormastes/work/rel100-default-nogc-async-mut` (`2.9 GB`) and `/Users/ormastes/work/rel100-file-to-obj-cleanup` (`3.2 GB`) — immediately restores free disk to **`~13.0 GiB`** before `native_cache`, the `128 MiB` FAT32 font disk, and QMP screendumps are written.
- [ ] **2. `llvm-objcopy` / LLVM Toolchain — `0` Action Needed for Live Verification (Decision Only If Strict Release-Attested Manifest Is Wanted Later):**
  - Keg-only Homebrew LLVM `23.1.1` (including `/opt/homebrew/opt/llvm@23/bin/llvm-objcopy`, `llvm-nm`, `llvm-objdump`, `llc`, `opt`, and `clang`) **is already installed on this Mac**, so direct Stage 2 `simple native-build` + QEMU QMP verification needs **zero installs**.
  - User direction is needed **only if** you also want `scripts/check/build-simpleos-arm64-desktop-engine2d-attested.shs` run verbatim later, because that release-attestation script rejects Homebrew `23.1.1` (`23.1.0` regex) and requires a `~15–30 GiB` GPG-signed `llvmorg-23.1.0-rc2` source checkout + Stage 3 compiler provenance manifest.
- [ ] **3. Optional Interactive Live QEMU Window Session (`-display cocoa`):**
  - Automated verification runs headlessly (`-display none`) via QMP `screendump` (`PPM -> PNG` inspected via `read_file`) and QMP `input-send-event`. Confirm if/when you want QEMU launched with **`-display cocoa`** on your macOS desktop for hands-on live window viewing and mouse/keyboard interaction.
