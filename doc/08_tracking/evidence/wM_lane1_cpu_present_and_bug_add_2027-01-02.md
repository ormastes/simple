# Wave M Lane 1 — `rt_cpu_present_pixels` Pure-Simple Refusal & Live Stage-2 `bug-add` Verification (2027-01-02)

## Environment & Binaries
- **Base Commit:** `b4d43664c4` (`origin/release/1.0.0`)
- **Branch:** `work/rel100-wM-lane1-cpu-present-and-bug-add`
- **Host:** `linux_x86_64`
- **Rust Seed (unit specs):** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple` (SHA-256: `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)
- **Admitted Stage-2 LLVM Binary (`S2_WI`):** `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wI_all_out/stage2/x86_64-unknown-linux-gnu/simple`
  - `candidate_sha256`: `8174f449ba826051e0bb3e93dda59d7d8cf8f772115fd817c0d2053f2c7c4bda`
  - `source_sha`: `6082bb045e` (`source_snapshot_sha256=38453b361deab24ddbf45706f295e632200e1200e17a867c55dab26cef9abb3d`)
  - `admission_identity`: `b568b27e6848493ceee1a0a551a5d9fd3a5caf74736935de67cb165fd15e2002`

---

## Target 1: `rt_cpu_present_pixels_has_no_implementation_2026-12-31` (`open -> closed`, `allowed_common_global`)

### Root Cause & Fix
- `src/lib/nogc_sync_mut/gpu/present_hooks.spl:3` declared `extern fn rt_cpu_present_pixels(pixels: [u32], w: i32, h: i32) -> bool` with no C, Rust, or Simple runtime backing anywhere under `src/`, causing native linking (notably Windows `llvm-mingw`) of programs using `CpuBackend3D` to fail with `undefined symbol: rt_cpu_present_pixels`.
- Replaced the unbacked `extern fn rt_cpu_present_pixels` in `src/lib/nogc_sync_mut/gpu/present_hooks.spl` with a pure-Simple dimension/buffer bounds check that explicitly refuses unbacked host presentation by returning `false`.
- `grep -rn rt_cpu_present_pixels src/` confirms **0 matches** in `src/`.

### Unit & Regression Specs (Rust Seed)
- `test/01_unit/lib/gpu/cpu_present_pixels_repro_spec.spl`: **3/3 PASS** (reproducer)
- `test/01_unit/lib/gpu/cpu_present_pixels_prevention_spec.spl`: **4/4 PASS** (prevention)
- `test/01_unit/lib/gc_async_mut/gpu/gc_gpu3d_hardening_spec.spl`: **18/18 PASS**
- `test/01_unit/lib/gpu/engine3d/backend_extension_compatibility_spec.spl`: **6/6 PASS**

### Live Stage-2 LLVM Native Build, Symbol Check, & Run Proof (`S2_WI`)
- Built a standalone native LLVM probe (`build/tmp_gate/cpu_present_native_probe.spl`, cleaned before commit) importing both `std.gpu.engine3d.backend_cpu.{CpuBackend3D}` and `std.nogc_sync_mut.gpu.present_hooks.{cpu_present_pixels}`, calling `cpu_present_pixels(...)`, `CpuBackend3D.create()`, `init(2, 2)`, `clear(0xFF123456u32)`, `present()`, `read_pixels()`, and `shutdown()`:
  - Command: `SIMPLE_LIB=src "$S2_WI" native-build --backend llvm --source src/lib --entry-closure --entry build/tmp_gate/cpu_present_native_probe.spl --output build/tmp_gate/cpu_present_native_probe`
  - Result: **`NATIVE_BUILD_RC=0`** (`11` modules compiled, `9` objects linked).
  - Symbol check (`nm -u` and `nm` on linked binary): **`NM_UNDEFINED_RT_CPU_PRESENT_PIXELS=0`**, **`NM_ANY_RT_CPU_PRESENT_PIXELS=0`**.
  - Execution: **`NATIVE_RUN_RC=0`**, stdout: `CPU_PRESENT_NATIVE_PROBE=PASS name=cpu3d px0=4279383126 len=4`.
- Stage-2 semantic check: `SIMPLE_LIB=src "$S2_WI" check src/lib/nogc_sync_mut/gpu/present_hooks.spl` -> **PASS (`exit 0`)**.
- Status: **`closed`** (`applicability=common`, `component_id=core_lib.gpu`, `confidence=reviewed`, `bug_disposition=allowed_common_global`).

---

## Target 2: `bug_add_rc78_ignores_flags_2026-12-23` (kept `verification_pending` + interpreter `rt_file_sync` fix)

### Live Stage-2 CLI Probes (`S2_WI`, `source_sha=6082bb045e`, ancestor of `8f88e36f53e`)
1. `SIMPLE_LIB=src "$S2_WI" bug-add` (missing `--id`):
   - Output: `Error: --id is required` + usage text, **`RC_NOARGS=1`** -> **PASS**.
2. `SIMPLE_LIB=src "$S2_WI" bug-add --bogus` (unknown flag):
   - Output: `Error: unknown option: --bogus` + usage text, **`RC_BOGUS=1`** -> **PASS**.
3. `SIMPLE_LIB=src "$S2_WI" bug-add --id=probe_wm_2027-01-02 --severity=p3 --title="Stage-2 live bug-add probe" --file=src/app/bug_add/main.spl --date=2027-01-02 --db="$PWD/build/tmp_gate/probe_bug_db.sdn"`:
   - Parsed all flags and wrote the `.csm` seal, then failed inside `SdnDatabase.save_exclusive()` -> `atomic_write_exclusive()` -> `file_sync()` with:
     ```
     Runtime error in src/app/bug_add/main.spl: Interpret error in app.bug_add.main: unbound extern function: rt_file_sync (no runtime binding) at :292:8
     ```
   - **`RC_VALID=1`** -> **FAIL** (honestly NOT force-closed).

### Root Cause & Fix for Remaining Interpreter Blocker
- `src/compiler/70.backend/backend/interpreter_run_abi.spl` bound `rt_file_fsync` (`_io_rt_arity_map["rt_file_fsync"] = 1`), `rt_file_create_excl`, and `rt_file_publish_noreplace`, but omitted `rt_file_sync` and `rt_dir_sync` (both of which are already backed in `std.nogc_sync_mut.sffi.fs.{file_sync, dir_sync}` and the C/Rust runtimes).
- Bound `rt_file_sync` -> `file_sync(a)` and `rt_dir_sync` -> `dir_sync(a)` in `src/compiler/70.backend/backend/interpreter_run_abi.spl`.
- Added unit spec `test/01_unit/compiler/backend/interpreter_file_sync_abi_spec.spl` (**2/2 PASS**) verifying `rt_file_sync` and `rt_dir_sync` dispatch, missing-path `false` return, and arity/type validation.
- Existing `bug-add` specs verified (Rust seed):
  - `test/01_unit/app/bug_add/bug_add_flag_validation_spec.spl`: **6/6 PASS**
  - `test/01_unit/app/bug_add/bug_add_dispatch_forward_args_spec.spl`: **4/4 PASS**
  - `test/01_unit/app/bug_add/bug_add_unreadable_db_rejection_spec.spl`: **2/2 PASS**
- Status: **kept `verification_pending`** honestly until a rebuilt Stage-2/Stage-4 CLI binary containing the `rt_file_sync`/`rt_dir_sync` interpreter ABI binding passes Check 3 (`simple bug-add --id=... --db=...` exits 0 and writes a valid `.sdn` file).
