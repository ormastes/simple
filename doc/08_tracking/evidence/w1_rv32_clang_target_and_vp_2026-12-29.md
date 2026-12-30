# W1-A Evidence: Target-Aware LLVM clang/llc Selection & VP Re-verification (`seed_emit_object_superlinear_hang_large_module_2026-07-20`)

- **Date:** 2026-12-29
- **Lane:** W1-A
- **Branch:** `work/w1-rv32-clang-target-and-vp-close-20261229`
- **Base ref:** `origin/release/1.0.0` (`838b21d4924c18970c9bc32a0f872831f8be3c84`)
- **Bug:** `seed_emit_object_superlinear_hang_large_module_2026-07-20`
- **Bug status:** `verification_pending` (HELD honestly — see Remaining Gate below)

## Host Tooling & Binaries

- **Rust bootstrap seed:** `/home/yoon/dev/simple/bin/simple` (`sha256: 8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`, `build-commit: 380c1296513a66266a61d2ea6f57e28aea4a4a12`)
- **Pure-Simple Stage-2 binary (pre-fix, Dec 29 10:01):** `/home/yoon/.cache/carbon-lp1-bin/stage2-wave2/simple` (`sha256: 6067e68c0068c917dc4c9b1bf20b69a7a813db32ffe7d15f5a7be13a5db7d7f2`, `Simple v1.0.1`)
- **Host LLVM capabilities (probed 2026-12-29):**
  - `/usr/bin/clang-23`, `/usr/local/bin/clang`, `/home/yoon/dev/llvm/install/bin/clang`: LLVM 23.1.0 — **NO** `riscv32` / `riscv64` target.
  - `/usr/bin/llc-23`, `/usr/local/bin/llc`, `/usr/lib/llvm-23/bin/llc`, `/home/yoon/dev/llvm/install/bin/llc`: LLVM 23.1.0 — **NO** `riscv32` / `riscv64` target.
  - `/usr/bin/clang-18` -> `/usr/lib/llvm-18/bin/clang`: Ubuntu clang 18.1.3 — **HAS** `riscv32` and `riscv64`.
  - `/usr/lib/llvm-18/bin/llc` (note: no `/usr/bin/llc-18` symlink): Ubuntu LLVM 18.1.3 — **HAS** `riscv32` and `riscv64`.
  - `/usr/lib/llvm-18/bin/ld.lld`, `/usr/lib/llvm-18/bin/llvm-nm`, `/usr/lib/llvm-18/bin/llvm-objcopy`: present.
- **QEMU:** `/home/yoon/.local/bin/qemu-system-riscv32` (QEMU 11.1.1).

## Code Fix: Target-Aware LLVM clang/llc Selection

- `src/compiler/95.interp/interpreter/llvm/tools.spl`:
  - Added `llvm_target_arch_for_triple(triple)` mapping target triples (including `riscv32imac-unknown-none-elf`, `x86_64-*`, `i686-*`, `thumbv7-*`, `armv7-*`, `arm64-*`, `wasm32-*`, etc.) to LLVM `Registered Targets:` tokens.
  - Added `llvm_registered_targets_has_arch(output, target_arch)` doing exact token matching under `Registered Targets:` (avoiding prefix confusion such as `riscv32`/`riscv64`, `x86`/`x86-64`, `arm`/`arm64`).
  - Added `_tool_supports_target(cmd, target_triple)` (probing `clang -print-targets` or `llc --version`, lock-guarded in-memory memoization respecting transient scopes).
  - Added `_linux_versioned_llvm_tool_paths(base_name)` fallback (`/usr/lib/llvm-23/bin/{base}` .. `/usr/lib/llvm-16/bin/{base}`) for explicit target lookups on Linux so `/usr/lib/llvm-18/bin/llc` is found even without `/usr/bin/llc-18`.
  - Added `find_tool_for_candidates_and_target`, `find_clang_for_target`, `find_llc_for_target`, keeping `find_clang()` / `find_llc()` untargeted behavior and strict native tool admission unchanged. Cache key includes `|target=<arch>` so untargeted hits cannot poison targeted lookups.
- `src/compiler/95.interp/interpreter/llvm/__init__.spl`: exported the new target-aware helpers.
- `src/compiler/70.backend/backend/llvm_backend_tools.spl`:
  - Added `_llvm_resolve_object_tools_for_target_v1(target_triple)` and `llvm_object_tool_pick_for_target_v1(target_triple)`.
  - Wired `llvm_compile_ir_at_paths_v1`, `compile_ir_to_object_path`, and `compile_ir_to_wasm` to pass their target triple.
  - Preserved `_llvm_resolve_object_tools_v1()` intact for source-inspection tests.
- `src/compiler/80.driver/driver_aot_codegen_pool_v1.spl`: switched `_driver_codegen_pool_prefetch_v1` to `llvm_object_tool_pick_for_target_v1(target)`.
- `src/compiler/70.backend/backend/baremetal_native_link.spl`: added `_baremetal_find_clang_for_target(plan.clang_target)` for `crt0` assembly.
- `config/build/carbon_lib_packs.sdn`: bumped `compiler_codegen` (`2.120.0` -> `2.121.0`) and `compiler_interp` (`1.11.0` -> `1.12.0`).
- `test/01_unit/compiler/95.interp/llvm_target_aware_tool_selection_spec.spl`: focused regression unit spec (mapping, exact matching, synthetic `SIMPLE_LLVM_BIN` override skipping `clang-23` lacking `riscv32`, and host `/usr/lib/llvm-18/bin/{clang,llc}` probe).

## Verification Results

### 1. Guards & Version Checks
- `sh scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS direct-env-runtime-guard`
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: `PASS — 16 pack(s) verified (rebuild=3 relink_only=0, 0 cycles, versions valid)` (`version_bump_required: 0`).

### 2. Unit Specs (seed interpreter `8fa24ec3...`)
- `test/01_unit/compiler/95.interp/llvm_target_aware_tool_selection_spec.spl`: **4/4 PASS** (re-run after warning cleanup: `4/4 PASS`).
- `test/01_unit/compiler/50.mir/mir_sorted_positions_spec.spl`: **4/4 PASS** (scaling budget included).
- `test/01_unit/compiler/mir_opt/var_reassign_analysis_spec.spl`: **31/31 PASS**.
- `test/01_unit/compiler/mir_opt/runtime_array_assignment_ssa_spec.spl`: **7/7 PASS**.
  - Total for `mir_sorted_positions_and_ssa`: **42/42 PASS**.
- `test/01_unit/compiler/95.interp/llvm_find_tool_cache_spec.spl`: **1/1 PASS**.
- `test/01_unit/compiler/backend/llvm_llc_probe_diagnostic_spec.spl`: **3/3 PASS**.
- `test/01_unit/compiler/driver/codegen_pool_strict_gnu_clang_spec.spl`: **7/7 PASS**.
- Note: `test/01_unit/compiler/backend/llvm_llc_tool_resolution_cache_spec.spl` errored on pre-existing seed-interpreter export mismatch (`Module "std.nogc_sync_mut.io.sysinfo_ops" does not export 'getpid'`); `stage2-wave2/simple` is a slim-core binary without embedded `simple_test_runner`.

### 3. `large_479_fn_emit` (Stage-2 ARM64 LLVM `6067e68c...`)
- Generated 479-function + `main` module (`build/w1_probe_big479/main.spl`, 4,315 lines).
- Compiled, linked, and executed with `SIMPLE_EMIT_TRACE`:
  - Wall time: **53.12 s** (`native_compile=3800 ms`, `link=4383 ms`), max RSS **1,886,668 KiB**.
  - Output: `big479=339313` (exact match to independent Python calculation `339313`).
  - Trace: `960` lines (480 `ssa` + 480 `translate`), linear `~0.8-1.5 ms/fn` (`f_0`..`f_99`..`f_478`), zero hang.

### 4. RV32 21-Section Minimal Firmware (Stage-2 `6067e68c...` + LLVM 18 + QEMU 11.1.1)
- Pre-fix baseline without `SIMPLE_LLVM_BIN`: `stage2-wave2/simple` selected `/usr/bin/clang-23` (no `riscv32`) and failed with LLVM 23 IR verifier error: `inlinable function call in a function with debug info must have a !dbg location`.
- With `SIMPLE_LLVM_BIN=/usr/lib/llvm-18/bin` and `PATH="/usr/lib/llvm-18/bin:$PATH"`:
  - Compiled all 21 RV32 minimal selftest functions to `build/w1_probe_rv32/fw.o` in **19.37 s** (`native_compile=229 ms`, max RSS `910,468 KiB`).
  - `file`: `ELF 32-bit LSB relocatable, UCB RISC-V, RVC, soft-float ABI, version 1 (SYSV), not stripped`.
  - Assembled `start.S` with `/usr/lib/llvm-18/bin/clang --target=riscv32-unknown-elf -march=rv32imac -mabi=ilp32` and linked with `/usr/lib/llvm-18/bin/ld.lld -m elf32lriscv -T src/os/kernel/arch/riscv32/linker.ld --no-relax --gc-sections`.
  - Booted under `/home/yoon/.local/bin/qemu-system-riscv32 -machine virt -cpu rv32 -m 128M -nographic -bios none`:
    - Serial log: **`ALL RV32 NVME FW CHECKS PASS`**.
- Self-checks:
  - `sh scripts/check/check-nvme-rv32-minimal-live.shs --self-check`: `NVMe RV32 admission self-check: PASS`.
  - `sh examples/09_embedded/simpleos_nvme_fw/fw_rv32/build.shs --self-test`: `STATUS: PASS nvme-rv32-build self-test`.

## Remaining Gate (Why Held `verification_pending`)

The acceptance criterion `rv32_nvme_minimal_live_qemu` points at the managed script `scripts/check/check-nvme-rv32-minimal-live.shs` with policy `all_required_routes`. That script requires pinned external authority/tool selectors (`SIMPLE_MANAGED_RUNTIME_AUTHORITY_PATH`, `NVME_RV32_{RUNNER,WRITER,TEMPLATE,AR,LD}` with SHA-256 pins) that are not provisioned in this host environment, and `stage2-wave2/simple` (`6067e68c...`) predates this commit so it still needed `SIMPLE_LLVM_BIN=/usr/lib/llvm-18/bin` to bypass `/usr/bin/clang-23`.

Accordingly, the bug is **held honestly at `verification_pending`** with two new passing receipts (`seed_w1a_mir_specs_20261229`, `s2_6067e68c_w1a_479fn_20261229`), no fabricated `pass` receipt for `rv32_nvme_minimal_live_qemu`, and an updated blocker recording that the missing-`riscv32` tool-selection defect is fixed in source and verified end-to-end unmanaged in QEMU.
