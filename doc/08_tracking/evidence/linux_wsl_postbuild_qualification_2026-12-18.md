# Linux WSL post-build qualification (2026-12-18)

Status: **partial PASS — PR #16210 PASS (3/3 modes); CRT specs PASS (8/8); Native CRT smoke FAIL (HIR lowering); Slimmed SSR hydration FAIL at test 11/19 (`i64.to_char` unresolved, TODO 51/52 remain open).**

Follows the failed 2026-12-16 build record in `doc/08_tracking/evidence/linux_wsl_postbuild_qualification_2026-12-16.md`.

## Host & binary provenance

| field | value |
|---|---|
| host | WSL `simple-crt-check-20261212` (Linux x86_64) |
| binary | `/var/tmp/simple-s2prod-out/bin/simple` |
| `--version` | `Simple v1.0.0-rc.1` |
| `sha256` | `de5147a45b3493f522a267da3f5be52c6acc89dba10161b71e1870552648065f` |
| `receipt.sdn` | `schema: simple-cross-platform-rc-receipt-v1`, `phase: 4`, `variant: release`, `composition: core-host-slim`, `overall_status: ok`, `bin_status: ok` |
| source | `/var/tmp/simple-seedboot-src` at `349501741d20533f80038333f5816aee19ea892a` (`head=` in `postbuild/summary.txt`) |
| producer | `stage2-admitted/simple` (sha256 `026cd5976d012690683416025406d5169377833b8480f364699a4d86486ddca5`); 1,628/1,628 Stage-2 objects compiled (`failed_workers=0`, `failed_modules=0`); Stage4 relinked using temporary tool shims matching upstream commits `c2cfe18405c` + `87863834ea9` and verified via `scripts/release/cross-compile-platform-rc.shs --verify --reuse-bin` |
| log root | `C:/dev/simple-linux-crt-wsl-20261212/postbuild/` (`summary.txt`, `<name>.log`, `<name>.time`, `stage2_admitted_hydration.txt`; local, uncommitted) |

Invocation note: the `core-host-slim` binary intentionally omits `simple_test_runner` (`simple test` exits `rc=2`, `CORE-E-OPTIONAL-TOOL`), so specs were executed directly with `SIMPLE_BINARY=SIMPLE_RUNTIME=/var/tmp/simple-s2prod-out/bin/simple` and `SIMPLE_LIB=/var/tmp/simple-seedboot-src/src` via `simple run --mode=interpreter`, `simple run`, and `simple native-build` + direct binary execution.

## 1. Inherent enum receivers — merged PR #16210 — PASS (3/3 modes)

Fix `738c93395b7` ("fix(interp): dereference inherent enum receivers", merge `4daefc0df13` on `release/1.0.0`).
Regression: `test/01_unit/language/enum_match_dispatch_spec.spl` (including `"dereferences an inherent receiver before matching self"`).

| run (`summary.txt` name) | command | mode | rc | result | peak_kb |
|---|---|---|---|---|---|
| `enum_match_dispatch_interp` | `simple run --mode=interpreter test/01_unit/language/enum_match_dispatch_spec.spl` | interpreter | `0` | `Results: 9 total, 9 passed, 0 failed` | `1135260` |
| `enum_match_dispatch_default` | `simple run test/01_unit/language/enum_match_dispatch_spec.spl` | default (`simple run`) | `0` | `Results: 9 total, 9 passed, 0 failed` | `1135024` |
| `enum_match_dispatch_native` | `simple native-build --backend llvm --runtime-owner c --runtime-bundle core-c-bootstrap --mode one-binary --threads 1 test/01_unit/language/enum_match_dispatch_spec.spl` + run binary | native (`llvm`) | `build_rc=0`, `run_rc=0` | `9/9 ... ok` (all cases including inherent receiver printed `ok`) | `build_peak_kb=3234924`, `peak_kb=2196` |

Verdict: **PASS (9/9 interpreter, 9/9 default, 9/9 native)**.

## 2. SSR hydration — TODO 51 and 52 — TIMEOUT (rows remain open)

Spec: `test/03_system/feature/features/ui_ssr_hydration/ui_ssr_hydration_spec.spl` (`--mode=interpreter`).

| candidate binary | sha256 | stage / phase | outcome | details |
|---|---|---|---|---|
| `s2prod` (`/var/tmp/simple-s2prod-out/bin/simple`) | `de5147a45b3493f522a267da3f5be52c6acc89dba10161b71e1870552648065f` | `phase: 4` (`core-host-slim`) | `rc=124` (`timeout 1800`) | Completed HIR lowering of all 820 transitive modules at `762872 ms`, then hit 1800s timeout (~12.9 GiB RSS observed during run; `executed=0`) |
| `stage2-admitted` (`.../stage2-admitted/simple`) | `026cd5976d012690683416025406d5169377833b8480f364699a4d86486ddca5` | `stage2` | `TIMEOUT_26M` (killed after ~26m) | Remained in run at ~9.45 GiB RSS (`stage2_admitted_hydration=TIMEOUT_26M`) |

Disposition: TODO 51 and TODO 52 remain **open** in `doc/08_tracking/todo/todo_db.sdn`.

## 3. CRT startup providers — `crt_startup_providers_missing_and_unqualified_2026-12-11`

Source-presence/ABI-shape specs run directly with `simple run --mode=interpreter` on `core-host-slim`: **8/8 PASS**.

| `summary.txt` name | spec | rc | result | peak_kb |
|---|---|---|---|---|
| `crt_pure_simple_platform_crts_and_entry_spec` | `test/01_unit/runtime/pure_simple_platform_crts_and_entry_spec.spl` | `0` | `Results: 7 total, 7 passed, 0 failed` | `1300864` |
| `crt_pure_simple_crt_architecture_abi_spec` | `test/01_unit/runtime/pure_simple_crt_architecture_abi_spec.spl` | `0` | `Results: 5 total, 5 passed, 0 failed` | `1265936` |
| `crt_runtime_owner_spec` | `test/01_unit/compiler/backend/runtime_owner_spec.spl` | `0` | `Results: 12 total, 12 passed, 0 failed` | `1740272` |
| `crt_pure_simple_runtime_owner_and_abi_spec` | `test/03_system/runtime/pure_simple_runtime_owner_and_abi_spec.spl` | `0` | `Results: 3 total, 3 passed, 0 failed` | `1273004` |
| `crt_pure_simple_startup_and_crt_spec` | `test/03_system/runtime/pure_simple_startup_and_crt_spec.spl` | `0` | `Results: 3 total, 3 passed, 0 failed` | `1138388` |
| `crt_genuine_shs_bootstrap_and_supervisor_spec` | `test/03_system/app/bootstrap/genuine_shs_bootstrap_and_supervisor_spec.spl` | `0` | `Results: 3 total, 3 passed, 0 failed` | `1275900` |
| `crt_pure_simple_dual_effect_and_perf_gate_spec` | `test/03_system/runtime/pure_simple_dual_effect_and_perf_gate_spec.spl` | `0` | `Results: 2 total, 2 passed, 0 failed` | `1136864` |
| `crt_pure_simple_abi_cutover_and_qualification_spec` | `test/03_system/app/runtime/feature/pure_simple_abi_cutover_and_qualification_spec.spl` | `0` | `Results: 3 total, 3 passed, 0 failed` | `1288056` |

Native CRT smoke (`SIMPLE_NATIVE_BUILD_RUST=0 SIMPLE_EXECUTION_MODE=interpret simple native-build --backend llvm --runtime-owner c --runtime-bundle core-c-bootstrap --mode one-binary --threads 1 test/04_smoke/native_llvm_crt_common_intrinsics.spl`):
- `crt_smoke_build`: **FAIL** (`build_rc=1`, `peak_kb=825608`) — HIR lowering error: `unresolved name: crt_second_address` (`:76:38`) and `unresolved name: crt_third_address` (`:77:38`).
- `crt_smoke_run`: `SKIPPED` (`build_failed_rc_1`).
- Items 1–5 in `doc/08_tracking/bug/crt_startup_providers_missing_and_unqualified_2026-12-11.md` remain **verification-pending**; Windows MSVC link + loader acceptance remains pending.

## Hydration Verification Update (2026-12-18)

Re-ran the slimmed `test/03_system/feature/features/ui_ssr_hydration/ui_ssr_hydration_spec.spl` (reduced from 820 to 136 transitive modules in PR #18221, source commit `34ce627d0e2`, copied to `/tmp/ui_ssr_hydration_spec_slim.spl`) sequentially in WSL `simple-crt-check-20261212` from `/var/tmp/simple-seedboot-src` with `SIMPLE_LIB=/var/tmp/simple-seedboot-src/src` and `timeout 600 /usr/bin/time -v`:

| candidate binary | sha256 | stage / phase | rc | elapsed | peak_kb | outcome |
|---|---|---|---|---|---|---|
| `s2prod` (`/var/tmp/simple-s2prod-out/bin/simple`) | `de5147a45b3493f522a267da3f5be52c6acc89dba10161b71e1870552648065f` | `phase: 4` (`Simple v1.0.0-rc.1`, TODO 51) | `1` | `3:20.37` | `2842460` | Completed 136-module HIR at `171384 ms`; first 10/19 `it` blocks printed `ok`, aborted on test 11 (`matches entity-escaped IDs and whitespace around equals`) before summary |
| `stage2-admitted` (`/var/tmp/simple-seedboot-out/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple`) | `026cd5976d012690683416025406d5169377833b8480f364699a4d86486ddca5` | `stage2` (TODO 52) | `1` | `2:05.10` | `2577288` | Completed 136-module HIR at `95988 ms`; first 10/19 `it` blocks printed `ok`, aborted on test 11 (`matches entity-escaped IDs and whitespace around equals`) before summary |

Exact interpreter error on both binaries:

```text
Runtime error in /tmp/ui_ssr_hydration_spec_slim.spl: Interpret error in .tmp.ui_ssr_hydration_spec_slim: unresolved method call: to_char (receiver kind i64) at src/lib/common/html/character_references.spl:465:5; candidates: lib.common.encoding.simd_text_ffi:rt_swi_byte_to_char lib.common.encoding.simd_text_ffi:rt_swi_byte_to_char lib.common.encoding.simd_text_ffi:rt_swi_byte_to_char lib.common.encoding.simd_text_ffi:rt_swi_byte_to_char at src/lib/common/html/character_references.spl:465:5
```

Logs: `C:/dev/simple-linux-crt-wsl-20261212/postbuild/ui_ssr_hydration_slim_s2prod.{log,time}` and `C:/dev/simple-linux-crt-wsl-20261212/postbuild/ui_ssr_hydration_slim_stage2.{log,time}`.

Disposition: Slimming eliminated the 1800s timeout (down to 2–3.3m and ~2.5–2.7 GiB peak RSS), exposing a live interpreter method-resolution failure on `i64.to_char()` in `src/lib/common/html/character_references.spl:465:5`. **TODO 51 and TODO 52 remain `open` in `doc/08_tracking/todo/todo_db.sdn`.**
