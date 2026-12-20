# Local Research — Pure Simple Runtime, Startup & Bootstrap

**Date:** 2026-12-10 (synced `release/1.0.0` at `817eae2dae5`)  
**Decision Plan:** [pure_simple_runtime_startup_bootstrap_plan_2026-12-10.md](../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_plan_2026-12-10.md)  
**Carbon Replan:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md)

---

## 1. Inspected Codebase Findings on `release/1.0.0`

1. **Runtime Owner Selector (`src/compiler/70.backend/backend/llvm_native_link_runtime_owner.spl`):**
   - `llvm_runtime_owner_v1()` currently reads `SIMPLE_RUNTIME_OWNER`, defaults to `"c"`, admits `"rust"` for A/B, and fails closed for `"simple"` (`unsupported runtime owner 'simple'`).
   - COFF (`coff_runtime_owner.spl`) and Mach-O (`macho_runtime_owner.spl`) ceding helpers already exist and are unit-tested by `test/01_unit/compiler/backend/runtime_owner_spec.spl`.
2. **Existing Simple Core (`src/runtime/simple_core/`):**
   - Contains 22 modules with 412 distinct line-anchored public `rt_*` names.
   - `src/runtime/simple_core/core_array.spl` implements `rt_array_len(array)` (`if array_is_valid(array) < 1: return 0; return array_len_value(array)`) but declares libc `malloc`/`calloc`/`realloc`/`free`/`memcpy` and raw `spl_load_*`/`spl_store_*`/`rt_string_*` externs at lines 1–45.
   - `src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl:455-476` emits `simple.dense.array_len` (checks `(raw & 7) == 1`, `raw >= 4096`, `kind == 2`, loads `i64` at `+8`, cold fallback to `rt_array_len`).
   - `src/lib/nogc_sync_mut/sffi/enum_wire.spl:26-46` relies on invalid array lengths returning `-1` or `0` (cannot satisfy multi-field arity `>= 2`).
3. **Startup & Embedded Assembly (`src/runtime/startup/`):**
   - `17` tracked `start.S` files; `7` sibling `start.spl` twins (`linux/x86_64`, `linux/riscv64`, `freebsd/x86_64`, `freebsd/x86`, `windows/x86_64`, `windows/x86`, `windows/arm64`); `linux/arm64/start.S` had no `start.spl` twin yet.
   - `src/runtime/startup/CMakeLists.txt` fell back silently to `SPL_PLATFORM=linux` for unknown `CMAKE_SYSTEM_NAME` and to `x86`/`x86_64` by `CMAKE_SIZEOF_VOID_P` for unknown processors.
   - `src/compiler/50.mir/mir_target_hir_asm_guard.spl` owns typed `TargetHIR` assembly target matching (`legacy` default, `shadow`/`typed` modes).
   - `release/support.sdn` pins `x86_64-pc-windows-msvc` as required for `rc` and `x86_64-unknown-linux-gnu` as required for `stable`/`alpha`/`beta`.
4. **Bootstrap, SHS & Process Supervision:**
   - `src/app/shs/main.spl` runs `HostedShell.hosted_on_host()`.
   - `scripts/bootstrap/bootstrap.shs` begins with `#!/bin/sh`; `scripts/bootstrap/phase1.sh` and `phase1.bat` delegate to `bootstrap.shs`; `scripts/bootstrap/bootstrap-session-exec.c` bakes in MSYS `sh.exe` on Windows alongside a POSIX `setsid` + Perl `ps` guard.
   - `scripts/bootstrap/tool-code-authority.spl` and `scripts/bootstrap/hello-sanity-matrix.spl` already exist beside their legacy `.py` owners.
5. **Dual-Run & Host Effects (`src/lib/nogc_sync_mut/io/read_only_file_view.spl`, `src/lib/common/spec/dual_run.spl`):**
   - `read_only_file_view.spl` wraps `rt_file_view_*` (`C` and `Rust` backings); `doc/08_tracking/bug/native_c_runtime_io_file_contract_sentinel_vs_raise_2026-12-09.md` records sentinel vs raise divergence on invalid file arguments.
6. **Carbon 16-Pack Boundary (`config/build/carbon_lib_packs.sdn`):**
   - 16 packs across waves `0..8`, `0` cycles; `src/app/cli/main.spl` closure ceiling `CLI_MAIN_CLOSURE_CEILING = 1669`. Pure migration policy/contract modules belong in `simple_common` (`src/lib/common/rt_hal/migration/`, unit `std-rt-base`), SOSIX session supervision in `simple_nogc_async_mut` (`src/lib/nogc_async_mut/sosix/`), and bootstrap CLI drivers in `src/app/bootstrap_builder/`.
