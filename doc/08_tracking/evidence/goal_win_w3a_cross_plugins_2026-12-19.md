# Windows Goal W3a Cross-Target & Backend Plugins Evidence (2026-12-19)

- **Worktree:** `C:/dev/wt-goal-w3-cross-plugins`
- **Branch:** `work/goal-win-w3-cross-plugins-20261219`
- **Base:** `origin/release/1.0.0` at `f7798e478f4a862e7cefa3ea2599585be4682bb9`
- **Code fix commit:** `8ad84d0dfc6e0842e7ec37c20ef1fc90180e0b51` (`fix(llvm,backend_plugin): enable +thumb-mode for Windows ARMv7 COFF`)
- **Host environment:** Windows x86_64
  - `SIMPLE_BIN`: `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe` (`Simple Language v1.0.0-rc.1`, `build-commit: 3643a5c531ad38988479da82b235f8fcdf310e7d`, `sha256: f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`)
  - `llvm-mingw`: `C:/dev/tool/llvm-mingw-20260908-ucrt-x86_64` (`clang version 23.1.1`, `Target: x86_64-w64-windows-gnu`)
  - `llvm-msvc`: `C:/dev/tool/clang+llvm-23.1.1-x86_64-pc-windows-msvc` (`LLVM version 23.1.1` `llc.exe`, `clang-cl.exe`)

## Summary Outcomes

| Bug ID | TODO | Outcome | Blocker / Remaining Gate |
|--------|------|---------|--------------------------|
| `armv7_windows_backend_plugin_target_rejected_2026_10_26` | `1559` | `open` (in-tree `+thumb-mode` defect fixed in `8ad84d0dfc6`; SPipe prevention added; live runtime+Thumb COFF toolchain link verified) | `blk_w3_armv7_rebuilt_llvm_compiler`: rebuilt pure-Simple LLVM compiler (`simple.exe`) needed for live `native-build --target armv7-w64-mingw32` |
| `cross_target_link_no_runtime_2026_10_26` | `1560` | `open` (no remaining in-tree defect found; live `i686-w64-windows-gnu` runtime compile + `llc` + `lld` PE32 link verified) | `blk_w3_i686_rebuilt_llvm_compiler`: rebuilt pure-Simple LLVM compiler (`simple.exe`) needed for live `native-build --target i686-w64-mingw32` |
| `windows_production_dynamic_backend_provider_incomplete_2026-10-05` | `1292` | `verification_pending` (C bridge + portable object ABI + selection/parity/descriptor/loader/shim specs pass; `portable_object_callback_v1` `+thumb-mode` hardened) | `blk_w2_prod_dll_todo1292`: rebuilt pure-Simple `simple.exe` (`--emit-shared` with 2026-12-18/19 wiring) needed to build/execute production `backend_{llvm,cranelift}.dll` on Windows |

## Item 1: `armv7_windows_backend_plugin_target_rejected_2026_10_26` (TODO 1559)

### Defect Discovered & Fixed (`8ad84d0dfc6e0842e7ec37c20ef1fc90180e0b51`)
- `llc -mtriple=armv7-w64-windows-gnu -filetype=obj` on any non-empty function failed with:
  `error: Function 'main' uses ARM instructions, but the target does not support ARM mode execution.` (`rc=1`).
- Windows ARMv7 COFF supports Thumb-2 only. Prior probes passed `printf ''` (empty module) to `llc` and did not catch the missing `+thumb-mode` target feature in `LlvmTargetConfig`.
- Fixed `src/compiler/70.backend/backend/llvm_target.spl` (`llvm_arm_windows_thumb_features`) across `for_target_portable_numeric_with_mode`, `for_target_with_mode`, and `llvm_explicit_target_config`, and `src/compiler/70.backend/backend_plugin/portable_object_callback_v1.spl` (`portable_object_llvm_config_v1`).
- Added SPipe prevention assertions in `test/01_unit/compiler/backend/llvm_target_object_format_spec.spl` and `test/01_unit/compiler/backend_plugin/portable_object_provider_wiring_spec.spl`.

### Exact Commands & Results
1. `clang` / `llc` ARMv7 Thumb-2 probe:
   - `llc -mtriple=armv7-w64-windows-gnu -mcpu=cortex-a7 -mattr=+neon,+vfp4 -filetype=obj ...` -> `rc=1` (before fix: ARM instructions unsupported)
   - `llc -mtriple=armv7-w64-windows-gnu -mcpu=cortex-a7 -mattr=+neon,+vfp4,+thumb-mode -filetype=obj ...` -> `rc=0`
   - `clang -c -x ir --target=armv7-w64-windows-gnu ... -Xclang -target-feature -Xclang +thumb-mode` -> `rc=0`
   - Live full `core-c` runtime compile (37 `.c` units via `clang --target=armv7-w64-windows-gnu`) + `llc` Thumb COFF object + `lld` link -> `LINK_RC=0`, `PE32 executable (console) ARMv7 Thumb, for MS Windows, 13 sections`.
2. `sh scripts/check/check-cross-target-link.shs --selftest` -> `exit=0` (`PASS — 10 selftest fixture(s) checked, 0 failures`).
3. `sh scripts/check/check-cross-target-link.shs --bin "$SIMPLE_BIN" --target i686-w64-mingw32 --target armv7-w64-mingw32` -> `exit=1` (`FAIL — 2 target(s) checked, failed: i686-w64-mingw32:rc=1 armv7-w64-mingw32:rc=1`).
   - Direct `SIMPLE_BIN` (`--entry`): `codegen init: Unsupported target architecture: Cranelift native builds do not support hosted armv7 yet; use --backend llvm for this lane` (`rc=1`).
   - Direct `SIMPLE_BIN` (`--backend llvm`): `error: native backend 'llvm' is not available in this build; rebuild the Rust driver with --features llvm or use --backend cranelift` (`rc=1`).
4. `SIMPLE_LIB=src "$SIMPLE_BIN" test test/01_unit/compiler/driver/versioned_backend_plugin_selection_spec.spl --mode=interpreter` -> `exit=0`, `15 total, 15 passed, 0 failed`.
5. `SIMPLE_LIB=src "$SIMPLE_BIN" test test/01_unit/compiler/backend/llvm_target_object_format_spec.spl --mode=interpreter` -> `exit=0`, `25 total, 25 passed, 0 failed`.

## Item 2: `cross_target_link_no_runtime_2026_10_26` (TODO 1560)

### Exact Commands & Results
1. Live full `core-c` runtime compile (37 `.c` units via `clang --target=i686-w64-windows-gnu`) + `llc -mtriple=i686-w64-windows-gnu` COFF object + `clang --target=i686-w64-windows-gnu -fuse-ld=lld` link -> `LINK_RC=0`, `PE32 executable (console) Intel 80386, for MS Windows, 14 sections`.
2. `SIMPLE_LIB=src "$SIMPLE_BIN" test test/01_unit/compiler/backend/hosted_c_target_guard_spec.spl --mode=interpreter` -> `exit=0`, `26 total, 26 passed, 0 failed`.
3. `sh scripts/check/check-cross-target-link.shs --selftest` -> `exit=0` (`PASS — 10 selftest fixture(s) checked, 0 failures`).
4. Live compiler probe (`SIMPLE_BIN` `--entry` `--target i686-w64-mingw32`): `codegen init: Compilation error: Support for this target has not been implemented yet` (`rc=1`); `--backend llvm`: `native backend 'llvm' is not available in this build` (`rc=1`).
5. `C:/dev/simple/bin/release/bootstrap-rc-1.0.0-rc.76/simple.exe` probe stalled in SCV cold-init at `65000/110138` (and predates 2026-12-18/19 fixes).

## Item 3: `windows_production_dynamic_backend_provider_incomplete_2026-10-05` (TODO 1292)

### Exact Commands & Results
1. `sh test/01_unit/compiler/backend_plugin/backend_plugin_v1_windows_bridge_test.shs` -> `exit=0` (`PASS Windows backend bridge: real DLL path/retained handle, session/buffer ownership, failure cleanup, descriptor and input rejection`).
2. `sh test/01_unit/compiler/backend_plugin/backend_plugin_v1_portable_object_abi_test.shs` -> `exit=0` (`PASS portable object provider ABI bridge (LLVM & Cranelift, describe, targets_wire, single/batch, diagnostic)`).
3. `MSYS_NO_PATHCONV=1 clang-cl.exe /TC /std:c11 /O2 -DSIMPLE_PORTABLE_PROVIDER_BACKEND_NAME=llvm -DSIMPLE_PORTABLE_PROVIDER_LLVM=1 /c src/compiler/70.backend/backend_plugin/abi/provider_portable_object_entry_v1.c ...` -> `exit=0`.
4. SSpec suite via `SIMPLE_LIB=src "$SIMPLE_BIN" test <spec> --mode=interpreter` (with `SIMPLE_LLVM_MINGW_ROOT=C:/dev/tool/llvm-mingw-20260908-ucrt-x86_64`):
   - `test/01_unit/compiler/driver/versioned_backend_plugin_selection_spec.spl`: `15/15 PASS` (`exit=0`)
   - `test/01_unit/compiler/backend_plugin/dynamic_real_descriptor_spec.spl`: `2/2 PASS` (`exit=0`)
   - `test/01_unit/compiler/backend_plugin/dynamic_aot_admitted_parity_spec.spl`: `3/3 PASS` (`exit=0`)
   - `test/01_unit/compiler/backend_plugin/dynamic_loader_spec.spl`: `7/7 PASS` (`exit=0`)
   - `test/01_unit/app/build/provider_shim_spec.spl`: `4/4 PASS` (`exit=0`)
   - `test/01_unit/compiler/backend_plugin/portable_object_provider_wiring_spec.spl`: `5/6 PASS, 1 FAIL` (`exit=1`; `loads and runs a compiled portable object provider library with full MIR transport`: `expected 105 to equal 0` because `SIMPLE_BIN` at `3643a5c531ad` predates `226d692de3e` SBQ1 request decoding in `src/compiler_rust/compiler/src/interpreter_extern/wsffi.rs`).
5. Production `backend_llvm.dll` / `backend_cranelift.dll` via `--emit-shared` remain blocked on a rebuilt pure-Simple `simple.exe` containing the 2026-12-18/19 `driver_object_provider_backend_v1` and Windows `clang-cl` shared-link fixes (`rc.76` predates 2026-12-18/19 and lacks `provider_portable_object_entry_v1`).

## Audits & Repo Gates
- `sh scripts/audit/direct-env-runtime-guard.shs --working` -> `exit=0` (`STATUS: PASS direct-env-runtime-guard`).
- `sh scripts/build/build-carbon-libs.shs --check-versions` -> `exit=0` (`PASS — 16 pack(s) verified (rebuild=16 relink_only=0, 0 cycles, versions valid)`).
- `sh scripts/check/check-bug-db-table-shape.shs` on all 3 modified `.sdn` shards -> `0 malformed` (see verification run after reseal).
- `sh scripts/check/check-sdn-crc32-sealed.shs --no-selftest --range origin/release/1.0.0..HEAD` -> `0 stale`, 1 `.csm` per modified `.sdn` (see verification run after commit).
