# Wave 2A Windows Prep & Custody Audit Receipts (`release/1.0.0`, 2026-12-27)

- **Host:** `DESKTOP-VMF96U6` (`windows_x86_64`, 24 cores, 64 GiB RAM, MSVC LLVM 23.1.1, `llvm-mingw-20260908-ucrt-x86_64`, Go `1.27.4`, Rust `1.93.1`)
- **Binary Under Test (`56e6b9de0c2`):** `stage2-runtime-authority/simple.exe` (`sha256: d806cbe85e7275669650aa903554da341f6acc337402cdb17cbd8a3b4e0144dc`)
- **Repo Tip During Checks:** `e80f9d00b97d4268f4c0b7b234ab0438d0afa170`

## Verified Passing Prep Checks
| TODO | Check | Result |
|---|---|---|
| `#347` | `test/01_unit/lib/scv/compile_snapshot_reuse_perf_spec.spl` (`--no-session-daemon`) | **3/3 PASS** (`0.92s`, `rc=0`). Fixed stale `test_ref` in `w3d_win_snapshot_reuse_spec` (`compiler/driver/` -> `lib/scv/`). Remains blocked on `< 0.1s` Stage-4 E2E target (`blk_347_stage4_sub01s`). |
| `#728` | `C:\dev\tool\Python312\python.exe scripts/check/test_startup_process_measure.py -v` | **22 tests OK (3 POSIX skipped)** (`37.9s`, `rc=0`; both Windows-only counter/timeout tests PASS). |
| `#728` | `test/01_unit/app/startup/startup_receipt_spec.spl` (`--no-session-daemon`) | **5/5 PASS** (`1.72s`, `rc=0`). Remains blocked on Windows/Linux Stage-4 CLI startup/memory measurements (`blk_728_win_linux_startup`). |
| `#1292` | `sh test/01_unit/compiler/backend_plugin/backend_plugin_v1_windows_bridge_test.shs` | **PASS** (`rc=0`). |
| `#1292` | `sh test/01_unit/compiler/backend_plugin/backend_plugin_v1_portable_object_abi_test.shs` | **PASS** (`rc=0`). |
| `#1292` | `test/01_unit/compiler/backend_plugin/portable_object_provider_wiring_spec.spl` (`--no-session-daemon`) | **6/6 PASS** (`30.5s`, `rc=0`; clears Dec-10 seed 5/6 status-105). Awaits post-MSVC-P4 production LLVM/Cranelift DLL build (`blk_w2_prod_dll_todo1292`). |
| `#365` | `test/03_system/app/container/feature/simple_container_cross_host_spec.spl` (`--no-session-daemon`) | **16/16 PASS** (`2.42s`, `rc=0`). Remains honestly `blocked` on off-host Linux rootless Podman (`#368`) and FreeBSD jail (`#374`). |
| `#727` | Pre-built C (`clang 23.1.1`), Rust (`1.93.1`), Go (`1.27.4`) `M00`–`M30` baselines | **12/12 executables built & `M30(World)` verified (`Hello World`, `rc=0`)** in host scratch dir. |

## Negative Custody Audit (`#1604` & `#1605`)
Verified read-only on `DESKTOP-VMF96U6`:
- `C:\dev\keep`: **ABSENT**
- `D:\wb`: **ABSENT**
- `handover-20261225`: **ABSENT**
- `work/ui-*` / `work/theme-*` / `work/wm-*` branches: **0 matches**
- `todo_scope_selectors` for both `#1604` and `#1605` are strictly `host_os=linux, backend=vulkan` (zero Windows build/runtime needed). Both remain honestly `blocked` on Linux-Vulkan custody (`Path A` physical old-disk transfer vs `Path B1` owner clean-room Linux approval).
