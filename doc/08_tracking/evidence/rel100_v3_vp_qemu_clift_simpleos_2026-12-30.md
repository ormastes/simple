# Evidence: Lane V3 (`work/rel100-close-vp-qemu-clift-20261230`) — FreeBSD QEMU, Cranelift Diag, SimpleOS x86_64

- **Date:** 2026-12-30
- **Branch:** `work/rel100-close-vp-qemu-clift-20261230` (target: `release/1.0.0`)
- **Base / tested commit:** `d657b9eea7f810e38ac658181edee1a37572a6c0` (`origin/release/1.0.0`)
- **Host:** Linux `aarch64` (`20` CPUs, `121Gi` RAM, `/dev/kvm` accessible, `367G` free disk)
- **Cached compilers (read-only):**
  - Pure-Simple Stage-2 (LLVM): `/home/yoon/.cache/vp-close-20261230/stage2/bin/simple` (`sha256: d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81`)
  - Rust seed (interpreter tests): `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple` (`sha256: 60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`)
  - Prior admitted Stage-2 (`f0fb3fd587a7`): `/home/yoon/.cache/rel100-close-s2/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple` (`sha256: 78be8750d44b917635d9920ec934350bc67959b6a22c00011dc2bdc6e2a508ee`)
- **Build policy:** Strict `SIMPLE_FILE_WORKERS=1` (`file -> obj` only); QEMU capped at `QEMU_MEM=8G`, `QEMU_CPUS=4`.

---

## Summary of Status Decisions (Tracking v2 §9)

| Bug ID | Previous | New | Decision |
|---|---|---|---|
| `stage3_scv_inventory_noncanonical_2026_09_20` | `verification_pending` | `verification_pending` | FreeBSD 14.4 `arm64` QEMU `--smoke` PASS (`59s`, KVM, `QEMU_MEM=8G`, `QEMU_CPUS=4`); `bootstrap-session-exec.c:878` already raised to `60000`ms (`3b0b6294be76a`); SCV cold-init + warm decode PASS on Linux Stage-2; SCV specs `9/9` + `3/3` PASS on seed interpreter. Held because `blk_freebsd_cold_readback` requires FreeBSD 14.4 `amd64` `32 GB` Stage-2 + Stage-3 cold-init (above Lane V3's `QEMU_MEM=8G` run / `16384M`, `QEMU_CPUS=4` cap and `aarch64` host KVM). |
| `stage2_native_build_codegen_worker_sigabrt_no_diagnostic_2026-11-12` | `verification_pending` | `verification_pending` | Diagnostic specs `2/2` + `3/3` PASS on seed interpreter; hooks present at `driver_aot_native_output.spl:4522,4621` and `native_file_unit_loop_v1.spl:149`. Cached Stage-2 (LLVM-only) refuses `--backend=cranelift` cleanly (`BUILD-MODE-E-CAPABILITY`, exit `2`). Held because `blk_vpl4_cranelift_native_build` requires a live self-hosted Cranelift compiler building `src/app/test_runner_new/main.spl` with `SIMPLE_FILE_WORKERS=0`. |
| `self_hosted_simpleos_target_native_build_crash_2026-07-11` | `verification_pending` | `verification_pending` | **New milestone:** x86_64 SimpleOS sysroot built/verified (`2114` strong symbols, `0` duplicates, `SDK_VERIFY_RC=0`); cached pure-Simple Stage-2 (`--backend llvm --target x86_64-unknown-simpleos`) compiled, linked, and published a static `x86-64` ELF (`70360` bytes, entry `0x40000000`, `0` undefined symbols, `sha256: e6d6da21d5021ce4443ffee9689b914fa0fb2ba6bbf514137ee46f3ce5eee4a4`, `rss_mib=562`). Specs `1/1` + `3/3` PASS on seed interpreter; `--path-check` and `--self-test` PASS. Held because `simpleos_sysroot_link_gate` requires canonical `stage=stage4` / `admission.env` at version `1.0.2` and `qemu-system-x86_64` guest `--version` execution. |

---

## 1. `stage3_scv_inventory_noncanonical_2026_09_20` (HELD `verification_pending`)

- `scripts/check/check-freebsd-bootstrap-qemu.shs --smoke --preflight` (`QEMU_ARCH=arm64 QEMU_MEM=8G QEMU_CPUS=4 QEMU_PORT=2222 QEMU_HOST_FREE_FLOOR_GIB=75`): **PASS** (`freebsd_qemu_preflight_checks=27`).
- `scripts/check/check-freebsd-bootstrap-qemu.shs --smoke`: **PASS** (`59s`, `accel=kvm`, `FreeBSD 14.4-RELEASE`, SSH + root SSH in `25s`, `clang` available, trivial C compile OK, clean shutdown).
- `scripts/bootstrap/bootstrap-session-exec.c:878`: confirmed already aligned to `60000`ms (commit `3b0b6294be76a`).
- Cached Stage-2 SCV cold-init on Linux: scanned `115991` lines, applied `59117` entries with zero `inventory-noncanonical` errors; subsequent warm decode loaded `59121` entries cleanly.
- Cached Rust seed interpreter specs:
  - `test/01_unit/lib/scv/compile_source_inventory_cold_spec.spl`: **9/9 PASS** (`RC5=0`)
  - `test/01_unit/lib/scv/compile_source_inventory_verified_digest_spec.spl`: **3/3 PASS** (`RC6=0`)
- Existing earlier-today FreeBSD 14.4 `arm64` KVM `32G`/`10 vCPU` log (`/home/yoon/.cache/vp-close-20261230/fbsd/logs/step1-stage2.log`, commit `6092edd06d1c694e8d178b9288e4bdf03f578e97`): Cargo PASS (`580s`), Stage-2 `native-build` `2029` modules PASS (`8,905,656 KiB` peak RSS), Stage-2 sanity + receiver proof PASS, aborted at `stage2-compiler-tests` (`exit=1`). Steps 2 and 3 were not reached.
- Cached Stage-2 `simple test` returned `RC=2` (`CORE-E-OPTIONAL-TOOL`: slim-core binary lacks `simple_test_runner`).
- Blocker `blk_freebsd_cold_readback` remains open: requires FreeBSD 14.4 `amd64` guest with `32 GB` RAM completing Steps 1–3 (`SIMPLE_SCV_INVENTORY_COLD_INIT=1 ... --resume-stage3-from-admitted=build/bootstrap --jobs=1`).

## 2. `stage2_native_build_codegen_worker_sigabrt_no_diagnostic_2026-11-12` (HELD `verification_pending`)

- Cached Rust seed interpreter specs:
  - `test/01_unit/compiler/driver_wave1/codegen_worker_sigabrt_diag_repro_spec.spl`: **2/2 PASS** (`RC1=0`)
  - `test/01_unit/compiler/driver_wave1/codegen_worker_sigabrt_diag_prevention_spec.spl`: **3/3 PASS** (`RC2=0`)
- Source hook verification:
  - `src/compiler/80.driver/driver_aot_native_output.spl:4522,4621` (`_driver_serial_codegen_announce_module_v1`)
  - `src/compiler/80.driver/driver_build/native_file_unit_loop_v1.spl:149` (`native_mir_shard_attribute_abort_v1` prior to seal)
- Cached Stage-2 (`d431057f...`, LLVM-only) Cranelift probes:
  - `native-build --backend=cranelift --runtime-bundle core-c-bootstrap --entry-closure ...`: `Error: BUILD-MODE-E-CAPABILITY: requested backend 'cranelift' is not available in this compiler binary; pass --backend=llvm` (`RC_CLIFT_CORE=2`)
  - `native-build --backend=cranelift --entry-closure ...`: same error (`RC_CLIFT_DEFAULT=2`)
- Blocker `blk_vpl4_cranelift_native_build` remains open: requires a live self-hosted Cranelift-enabled compiler building `src/app/test_runner_new/main.spl` (`--threads 2` and `--threads 1`) on `SIMPLE_FILE_WORKERS=0` (requires explicit user approval).

## 3. `self_hosted_simpleos_target_native_build_crash_2026-07-11` (HELD `verification_pending`)

- SimpleOS `x86_64` sysroot (`CC=/home/yoon/dev/llvm/install/bin/clang AR=llvm-ar NM=llvm-nm sh src/os/port/llvm/sysroot.shs`):
  - `SYSROOT_RC=0`
  - `--census`: `PASS — 2114 strong symbol(s) checked, 0 duplicates` (`CENSUS_RC=0`)
  - `--census-selftest`: `PASS — census selftest, 6 fixtures` (`CENSUS_SELF_RC=0`)
  - `simpleos_sdk_verify . build/os/sysroot x86_64`: `SDK_VERIFY_RC=0`
  - Artifact SHA-256 digests:
    - `libsimpleos_c.a`: `561afd07a18fdb757f4caca0f52c29401b28499300d4c9c277be8c9f488efd4e`
    - `libsimple_runtime_native.a` / `libsimple_runtime.a`: `a901dbfd1a43278cfee3b68aea69ddb0d27bd44e415e3deec06b610b61b8382b`
    - `crt0.o`: `ad3a5775a883e8bdb349e91c51cce5ba73621f1b99483d4fc274310e9f276aa8`
    - `simple_entry.o`: `7ccdc0ebf75664f0eb9fd4a8fbde805f80d25fc0a9916c2c4f989c02159cb8c1`
    - `sysroot-receipt.sdn`: `8466ba3064888eabc98c1f433b49bb4155fa336fe810aa27223f734059e9e21f`
- Pure-Simple Stage-2 target `native-build` milestone (`SIMPLE_FILE_WORKERS=1`):
  - Command: `SIMPLE_FILE_WORKERS=1 /home/yoon/.cache/vp-close-20261230/stage2/bin/simple native-build --backend llvm --source examples/01_getting_started --entry-closure --entry examples/01_getting_started/hello_native.spl --target x86_64-unknown-simpleos -o build/tmp/hello_simpleos_v3.elf`
  - Exit: `0` (`RC_SOS_HELLO=0`), zero crash/core dump, `rss_mib=562`
  - Output: `build/tmp/hello_simpleos_v3.elf` (`70360` bytes, `sha256: e6d6da21d5021ce4443ffee9689b914fa0fb2ba6bbf514137ee46f3ce5eee4a4`)
  - `llvm-readelf -h -l`: `EXEC`, `Advanced Micro Devices X86-64`, entry `0x40000000`, 4 static `LOAD` segments (`.text` R E at `0x40000000`, `.rodata` R at `0x4000a000`, `.data/.got/.init_array` RW at `0x4000e000`, `.bss` RW at `0x4000f000`)
  - `llvm-nm -u`: `0` undefined symbols
- Specs (cached Rust seed interpreter):
  - `test/03_system/os/simpleos_native_build_entry_closure_spec.spl`: **1/1 PASS** (`RC3=0`)
  - `test/01_unit/compiler/backend/simpleos_freestanding_entry_preinit_spec.spl`: **3/3 PASS** (`RC4=0`)
- Wrapper & authority checks:
  - `sh scripts/os/simpleos-native-build.shs --path-check`: **PASS** (`3/3 ALIVE`, `target=x86_64-unknown-simpleos`)
  - `sh scripts/os/provision_simpleos_guest_simple_fs.shs --self-test`: **PASS** (`forged_stamp=reject forged_receipt=reject`)
  - Cached Stage-2 (`stage2/bin/simple`): `--validate-builder` `RC=1` (`builder admission receipt is not canonical`); `simpleos-native-build.shs` `RC=1` (`failed the environment-write probe`).
  - Prior admitted Stage-2 (`rel100-close-s2/.../stage2-admitted/simple`, built `2026-12-29` from `f0fb3fd587a7`): `simple_compiler_select` `RC=0`, `--validate-builder` `RC=1` (`stage2-sanity-error: field 'version_expected' was '1.0.1', canonical release version is '1.0.2'`).
- Blocker `blk_simpleos_sysroot` remains open for canonical `stage=stage4` / `1.0.2` `admission.env`, full `scripts/os/simpleos-native-build.shs` build of `src/app/simpleos_tool/main.spl`, and `qemu-system-x86_64` guest `--version` execution.

## 4. Audits

- `sh scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS` (`RC=0`)
- `sh scripts/build/build-carbon-libs.shs --check-versions --base d657b9eea7f810e38ac658181edee1a37572a6c0`: `PASS — 16 pack(s) verified (rebuild=0 relink_only=0, 0 cycles, versions valid)` (`RC=0`). Against the moved local `origin/release/1.0.0`, it reported pre-existing drift unrelated to this docs/tracking-only diff (`VERSION_ROLLBACK: simple_gc_async_mut 3.94.0 -> 3.93.0`, `ABI 3.94 -> 3.93`).
