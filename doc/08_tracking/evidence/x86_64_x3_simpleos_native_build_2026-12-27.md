# Evidence: `self_hosted_simpleos_target_native_build_crash_2026-07-11` (Linux x86_64 Lane X3)

- **Date:** 2026-12-27
- **Bug ID:** `self_hosted_simpleos_target_native_build_crash_2026-07-11`
- **Lane:** Carbon Lane X3 (`work/rel100-x86-x3-simpleos-native-build-20261227`)
- **Base Commit (`origin/release/1.0.0`):** `83116cadc75b3be6ceb46455726b7e92ba374372`
- **Host:** `Linux amd-amd-128gb x86_64` (`/usr/lib/llvm-23/bin/clang`, `llvm-ar`, `llvm-nm`, `ld.lld`; `qemu-system-x86_64` not installed)
- **Status Transition:** `verification_pending` -> `verification_pending` (compiler freestanding entry-shim link regression fixed + verified; `blk_simpleos_sysroot` narrowed honestly to missing Stage-2+/Stage-4 `admission.env` builder and `qemu-system-x86_64` guest execution)

---

## 1. Host & Release Binary Audit

- Unpacked Linux `x86_64` RC compiler tested:
  - Package: `simple-bootstrap-1.0.0-rc.87-linux-x86_64.spk` (`sha256: 081498a4f4fd6daa4c945f5c933a6969653ec55eb86abc00de298ba019cb14e9`)
  - Launcher: `/tmp/rc87-linux-x86_64/unpacked/simple-bootstrap-1.0.0-rc.87-linux-x86_64/bin/simple` (`sha256: 8a2f63868a1690926265d9ba2e2363e33e92aeceae5a81f45b25572589b8b618`)
  - Runtime binary: `bin/simple-runtime` (`sha256: 55e1303c464c2fba48e42ff93d42c61c0e8c6be304ea3d6ad8e024b710bbd55c`)
  - Package metadata: `PHASE=1`, `BUILD_VARIANT=release`, `ESSENTIALS`: `simple_cli=not-built: phase 1 is below 3`
- GitHub Releases audit (`ormastes/simple`, `rc-1.0.0-rc.87` down to `rc-1.0.0-rc.78`):
  - `rc-1.0.0-rc.87`, `rc.86`, `rc.85`, `rc.84`, `rc.83`, `rc.82`, `rc.78`: `phase-ladder-release.sdn` reports `platform: linux-x86_64`, `highest_phase: 1`.
  - `rc-1.0.0-rc.81`: `PHASE=2` (`deploy-gh-rc-local.shs` rejects as `< PHASE=4`, and no Stage-2 `admission.env` authority bundle is included).
  - `rc-1.0.0-rc.80`, `rc.79`: `linux-x86_64` `not_selected`.
  - No Stage-4 (`PHASE=4`) self-hosted `linux-x86_64` compiler binary is available locally or on GitHub Releases, and `qemu-system-x86_64` is absent on `amd-amd-128gb`. Per closure policy, Stage-4 / guest execution is **not** fabricated from a `PHASE=1` binary.

---

## 2. SimpleOS `x86_64` Sysroot & Target `simple-core` Runtime Provisioning

1. **Sysroot build & SDK receipt verification (`83116cadc7`):**
   ```sh
   SIMPLE_BUILD_JOBS=4 PATH="/usr/lib/llvm-23/bin:$PATH" \
     CC=/usr/lib/llvm-23/bin/clang CXX=/usr/lib/llvm-23/bin/clang++ \
     AR=/usr/lib/llvm-23/bin/llvm-ar NM=/usr/lib/llvm-23/bin/llvm-nm \
     sh src/os/port/llvm/sysroot.shs
   ```
   - Installed 51 headers, built `libsimpleos_c.a`, `crt0.o`, `simple_entry.o`, `libsimple_runtime_compat.a`, and cross-compiled the 15-member `libsimple_runtime_native.a` (`libsimple_runtime.a`).
   - Strong-symbol duplicate census: `PASS` (`0` duplicates across `libsimpleos_c.a` and `libsimple_runtime_native.a`).
   - `simpleos_sdk_verify . build/os/sysroot x86_64`: `PASS`.
   - Produced `build/os/sysroot/share/simpleos/sysroot-receipt.sdn` (`sha256: ea586fae43e2650b96205fed489a788fd5e4ca4de01f6dfc530f7391caf13627`):
     - `crt0.o`: `ad3a5775a883e8bdb349e91c51cce5ba73621f1b99483d4fc274310e9f276aa8`
     - `libsimpleos_c.a`: `7bf2152dd211af00e636f9509d0f72952135631fa6919df1b6e49a4d61aea73c`
     - `libsimple_runtime.a`: `c29df7094e252af56d6d51d904d5e976c096912c3a6ee6c1202a2685e257a1d7`

2. **Target `simple-core` runtime archive (`x86_64-unknown-simpleos`):**
   ```sh
   PATH="/usr/lib/llvm-23/bin:$PATH" \
     SIMPLE_BINARY=/tmp/rc87-linux-x86_64/unpacked/simple-bootstrap-1.0.0-rc.87-linux-x86_64/bin/simple \
     SIMPLE_CORE_BUILD_DIR=build/os/simple-core-simpleos \
     SIMPLE_CORE_BACKEND=llvm \
     BUILD_DIR=build/os/simple-core-simpleos/work \
     ARCHIVE_ONLY=1 TARGET=x86_64-unknown-simpleos \
     sh scripts/check/check-simple-core-runtime-smoke.shs
   ```
   - Verdict: `simple_core_archive_complete=true` (exit `0`), zero `FAILED FILES` (including `core_string.spl`), zero duplicate leaf symbols, all required `CORE_REQUIRED_RUNTIME_SYMBOLS` indexed.
   - Artifact: `build/os/simple-core-simpleos/libsimple_runtime.a` (`962,670` bytes, `sha256: 33b99fe28e58b6cd42fb2f511c00a3527448fd8917be121cf84bb05a48af3965`).

---

## 3. Target `native-build` Reproduction, Uncovered Link Defect & Fix

1. **No core dump / cache-before-write crash:**
   - Running `native-build --backend llvm --source examples/01_getting_started --entry-closure --entry examples/01_getting_started/hello_native.spl --target x86_64-unknown-simpleos` with `rc-1.0.0-rc.87` does **not** dump core or crash on `rt_env_set`.
   - Frontend parse cache (`[frontend-cache] hits=0 misses=1 parses=1`), HIR lowering, MIR lowering (`[mir] 1/1`), and LLVM object codegen (`[codegen] 1/1`) all complete cleanly.
   - `--emit-archive -o build/tmp/simpleos-hello.a` exits `0` (`sha256: 6ba19a6973d88d2881eff87ddb592df358f9fda86c308e69ccb97019dcda39c9`, defining `__simple_main` and referencing `rt_println_str`).
   - Note: `--backend cranelift` fails closed by capability design (`BUILD-MODE-E-CAPABILITY: requested backend 'cranelift' is unqualified on this host/target; pass --backend=llvm`).

2. **Real SimpleOS userland link defect uncovered & fixed:**
   - With `build/os/sysroot/share/simpleos/sysroot-receipt.sdn` provisioned, full executable `native-build --backend llvm ... --target x86_64-unknown-simpleos` passed `simpleos_sysroot_validate_sdk_v1` and failed in the SimpleOS x86_64 user linker with:
     ```text
     error: LLVM native linking failed: SimpleOS x86_64 user internal link failed: internal engine: undefined symbol: rt_browser_renderer_preinit_enter
     ```
   - **Root cause:** `link_simpleos_x86_64_user_with_engine_v1` and `link_simpleos_user_with_engine_v1` (`src/compiler/70.backend/backend/simpleos_native_linkers.spl`) invoke `compile_entry_point_c(..., "x86_64-unknown-none-elf")` (or per-arch freestanding triples) with `standalone_simple_core = false`. In `src/compiler/70.backend/backend/llvm_native_link_hosted_support.spl`, `compile_entry_point_c_with_receipt_v2` emitted `extern void rt_browser_renderer_preinit_enter(int, char**, char**); rt_browser_renderer_preinit_enter(argc, argv, environ);` under `#if !defined(_WIN32)` even for freestanding/SimpleOS `target_triple`s. SimpleOS userland sysroots omit POSIX `src/runtime/runtime_process.c` in favor of `src/os/libc/simpleos_runtime_process.c`, leaving `rt_browser_renderer_preinit_enter` undefined.
   - **Fix:** Added `entry_point_c_target_is_freestanding(target_triple)` in `src/compiler/70.backend/backend/llvm_native_link_hosted_support.spl` (`sha256: 89a34698aa5ddd9a7a95c73738fefbeba9260a316642e203485987d6f469dcf3`) and gated the `rt_browser_renderer_preinit_enter` block on `elif not entry_point_c_target_is_freestanding(target_triple):`.
   - **Static SimpleOS x86_64 user ELF link verification:** Linked `build/os/sysroot/lib/crt0.o` + freestanding `simple_entry.o` + `hello_native` target object + `build/os/sysroot/lib/libsimple_runtime.a` + `build/os/sysroot/lib/libsimpleos_c.a` via `/usr/lib/llvm-23/bin/ld.lld -T build/os/sysroot/share/simpleos/simpleos.ld -nostdlib -static --gc-sections -o build/tmp/simpleos-hello-user.elf`:
     - Exit code: `0` (zero undefined symbols)
     - `file`: `ELF 64-bit LSB executable, x86-64, version 1 (SYSV), statically linked, with debug_info, not stripped`
     - `readelf -h -l`: `EXEC`, `Advanced Micro Devices X86-64`, `Entry point address: 0x40000000`, static `LOAD` segments at `0x40000000` (`R E`), `0x4000a000` (`R`), `0x4000b000` (`RW`, `.data .got .init_array`), `0x4000b1c0` (`RW`, `.fini_array .tdata .tbss .bss`), no `INTERP` header.
     - Artifact digest: `55ad3f7587945e44ee99698d60c61c8a073a9d9969d60c7f7fe3173b36d38f1c`.

---

## 4. SPipe Specs & Wrapper Gate Verification (`SIMPLE_FILE_WORKERS=1`, Sequential)

| Check / Spec | Result | Details / Digest |
|---|---|---|
| `test/03_system/os/simpleos_native_build_entry_closure_spec.spl` | `1/1 PASS` (exit `0`) | Spec `sha256: 7ee03eba86edb343cf08209dd5833dcd5c564b31e925a026cc89c0c45832a71f` |
| `test/01_unit/compiler/backend/simpleos_freestanding_entry_preinit_spec.spl` | `3/3 PASS` (exit `0`) | Prevention spec `sha256: b027f3f40a9befa1bf231d2d49cc602515b89be70a2081afab452a5b1fb12fb1` |
| `test/01_unit/compiler/backend/hosted_startup_entry_contract_spec.spl` | `2/2 PASS` (exit `0`) | Regression check confirming hosted startup ordering remains intact |
| `sh scripts/os/simpleos-native-build.shs --path-check` | `PASS` (exit `0`) | `3/3 ALIVE` (`target=x86_64-unknown-simpleos`) |
| `sh scripts/os/provision_simpleos_guest_simple_fs.shs --self-test` | `PASS` (exit `0`) | `forged_stamp=reject forged_receipt=reject` |
| `SIMPLE_BUILD_COMPILER=<rc87> SIMPLE_NATIVE_BACKEND=llvm sh scripts/os/simpleos-native-build.shs` | `FAIL-CLOSED` (exit `1`) | Passes `simple_compiler_select`, then fails closed at `provision_simpleos_guest_simple_fs.shs --validate-builder`: `error: selected compiler lacks canonical Stage2 admission authority` |

### Remaining Gate Requirements (`blk_simpleos_sysroot`)

1. **Admitted Stage-2+/Stage-4 self-hosted Linux `x86_64` compiler (`admission.env`):** Required by `scripts/os/simpleos-native-build.shs` (`provision_simpleos_guest_simple_fs.shs --validate-builder`) and criterion `simpleos_sysroot_link_gate` (`route_ref: stage4_simpleos_sysroot`), plus built with the fixed `llvm_native_link_hosted_support.spl`.
   - *Follow-up note for the protected bootstrap-script owner:* `scripts/os/simpleos-native-build.shs` lines 183–204 currently copy `$TARGET_RUNTIME` over `build/os/sysroot/lib/libsimple_runtime.a` and `ar r` C runtime objects into `build/os/sysroot/lib/libsimple_runtime.a` after `sysroot.shs` seals `sysroot-receipt.sdn`, which will trip `simpleos_sysroot_validate_sdk_v1` unless merged into `$TARGET_RUNTIME` (`SIMPLE_SIMPLE_CORE_PATH`) instead of mutating `build/os/sysroot/lib/libsimple_runtime.a`.
2. **SimpleOS `x86_64` guest execution (`qemu-system-x86_64`):** Required to verify non-crashing guest `--version` execution of the linked `bin/release/x86_64-unknown-simpleos/simple` payload.
