# Stage-4 (`dd6ad615d4f`) Bug Verification & Closure Evidence (2026-12-21)

- **Immutable source lineage:** `dd6ad615d4f2a5d4490a451d4b5231d5be95be79` (`/home/yoon/dev/rel100-p3-verify`, `dirty=0`)
- **Stage-4 binaries exercised:**
  - `p4/simple`: `sha256:303df736aef71977924542e08e48a4c0e01e6ca0c33c5e9f45295528f3d66ab7` (`70M`, `PHASE=4`, `Simple v1.0.0-rc.1`)
  - `p4/essentials/simple_cli`: `sha256:34ed7da71c66bdcb4934b72203f8228423df1cb2bed6093c04440ca8d9e713b9` (`70M`, `Simple v1.0.0-rc.1`)
  - Rust bootstrap seed (used only for Probe A `route=interp` spec): `sha256:d99f98ab558214aa45ff744ea7b945db997c91c5e7de6ebf788c93d21c133bab` (`src/compiler_rust/target/bootstrap/simple`)
- **PR worktree base:** `origin/release/1.0.0` (`e8a70549e8a8df42b6431ac5f8c9c75693011fc8`)

## Summary Table

| Bug ID | Severity | Decision | Key Evidence |
|---|---|---|---|
| `stage2_file_view_nonconstant_default_2026-12-08` | P1 | **closed** | Default sharded `p4/simple native-build` 4-arg `read_only_file_view_open_v1` probe: `10/10` linked, SMF-packaged, `FV_BUILD_RC=0`, `FV_OK`, `FV_RUN_RC=0` (peak `1.7G`). Prior specs `5/5`, `7/7`, `46/46` passed. |
| `full_cli_hir_attr_required_uninit_imported_struct_constructions_2026-12-12` | P1 | **closed** | `p4/essentials/simple_cli` full-CLI native closure built & linked `1,632/1,632` objects (`src/app/cli/_CliMain/main_and_help.spl` present in `phase4-essentials/build_cache.sdn`), `0` `E_ATTR_REQUIRED_UNINIT` diagnostics, Hello native smoke PASS (`p4-hello-ok`). All 5 proxy specs already passed (`8/8`, `3/3`, `3/3`, `2/2`, `2/2`). |
| `parser_cli_float_lit_f64_into_text_param_2026-11-06` | P1 | **closed** | Default Advisory profile `p4/simple native-build` rejects `take_text(1.5)` with `E-TYPE-FLOAT-TEXT` on both `--backend=llvm` (`rc=1`) and `--backend=cranelift` (`rc=1`). Probe A (`typecheck_float_text_default_compile_gate_spec.spl`, seed `route=interp`) **4/4 PASS** (`43.4s`). |
| `interpreter_index_store_leaves_unknown_value_rc71_2026-12-13` | P1 | **verification_pending** (updated) | Probe B single-file 3-shape repro passed on `p4/essentials/simple_cli --mode=interpreter` (`BUG2_REPRO a=1 b=1 c=9 d=10`, `rc=0`). Full 495-module SSpecs (`interpreter_index_store_value_spec.spl`, `interpreter_backend_index_store_owned_spec.spl`) hit `720s` timeout at `194–196/495` HIR modules (`~3.5 GiB` RSS). Kept `verification_pending` honestly; `close_evidence` updated to distinct specs. |
| `linux_phase2_ordinary_runtime_link_undefined_2026-12-17` (md doc) | high | **closed** | `build-next-phase-ci.shs` fix landed pre-squash (`7a26d97c111`); companion `phase-ladder-step.shs` `build_essentials()` fix merged in PR `#18615` (`39ca173c91d`). Linux `core-c-bootstrap` Phase 2/3/4 + `simple_cli` link (`1,632/1,632`, `0` undefined) & Hello PASS; `check-no-shard-build-default.shs` PASS (`68,055` files scanned, `4` bootstrap scripts checked). |

## Detailed Probe Receipts

### 1. `stage2_file_view_nonconstant_default_2026-12-08` (Lane 3c)

- Probe file: `build/bugclose-p4/file_view_4arg_probe.spl` (4-arg call omitting the 5th default `address_space_budget: u64 = FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1`)
- Command (default sharded mode, `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM` unset):
  ```sh
  env -u SIMPLE_BOOTSTRAP_WHOLE_PROGRAM \
    SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap SIMPLE_LIB=src \
    systemd-run --user --scope -p MemoryMax=8G \
    timeout 480 /home/yoon/dev/rel100-p4-run/out/linux-x86_64-p4/simple native-build \
      --runtime-bundle core-c-bootstrap --threads 2 --low-memory \
      --source src/lib --entry build/bugclose-p4/file_view_4arg_probe.spl \
      --output build/bugclose-p4/file_view_4arg_probe
  ```
- Result: warm run `3m5s`, peak `1.7G`, `[mir-shard] link modules=10 objects=10 objectless=0`, `phase=link state=succeeded`, `phase=smf_package state=complete`, `FV_BUILD_RC=0`, stdout `FV_OK`, `FV_RUN_RC=0`. (Initial cold run reached module 9/10 at 300s timeout with `sealed_failed=0` before the warm completion.)

### 2. `full_cli_hir_attr_required_uninit_imported_struct_constructions_2026-12-12` (Lane 3a)

- `grep -c E_ATTR_REQUIRED_UNINIT /home/yoon/dev/rel100-p4-run/out/linux-x86_64-p4/essentials/simple_cli.log` -> `0`.
- `phase4-essentials/build_cache.sdn` confirms `src/app/cli/_CliMain/main_and_help.spl` compiled (`aot-cdae5aa6b568ba9034e4d6e7005f1b23b9043f5841be53a2c06e711966759fff.o`), and `simple_cli.log` reports `[build] phase=link state=succeeded unit_kind=objects done=1632 total=1632` followed by `[native-build] Artifact published: .../essentials/simple_cli` and Hello native smoke `p4-hello-ok` (`build_wall_s=55.48`, `build_maxrss_kib=775060`, `run_wall_s=0.00`, `run_maxrss_kib=1592`).
- Scope note: `examples/10_tooling/trace32_tools/cmm_lsp/cmm_parser_expr.spl`, `src/os/kernel/arch_adapt/x86_64/paging.spl`, and `src/app/test_runner_new/execution_strategy.spl` are not part of `simple_cli`'s entry-closure cache (`1,791` lines in `build_cache.sdn`). Single-file `simple_cli check` on those files stops at `missing module surface` (expected without multi-module source roots). Their contract specs (`crit_cmm_proxy` `3/3`, `crit_pmm_proxy` `2/2`, `crit_runner_proxy` `2/2`) already pass.

### 3. `parser_cli_float_lit_f64_into_text_param_2026-11-06` (Lane 2a + Probe A)

- Probe file: `build/bugclose-p4/float_text_probe.spl` (`fn take_text(s: text) -> i64: s.len()` / `fn main() -> i64: take_text(1.5)`).
- Commands (default Advisory profile, `SIMPLE_TYPECHECK_PROFILE` unset):
  ```sh
  env -u SIMPLE_TYPECHECK_PROFILE SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap SIMPLE_LIB=src \
    systemd-run --user --scope -p MemoryMax=8G \
    timeout 300 /home/yoon/dev/rel100-p4-run/out/linux-x86_64-p4/simple native-build \
      --backend=<llvm|cranelift> --runtime-bundle core-c-bootstrap --threads 2 --low-memory \
      --source src/lib --entry build/bugclose-p4/float_text_probe.spl \
      --output build/bugclose-p4/float_text_probe_<llvm|cl>
  ```
- Result: BOTH backends rejected with `rc=1` (`LANE2_LLVM_RC=1`, `LANE2_CL_RC=1`) and emitted:
  `E-TYPE-FLOAT-TEXT: 5:15: type mismatch: expected HirTypeKind::Str, found HirTypeKind::Float(64)|||HELP:a float value cannot be passed where text is expected; format explicitly before calling|||NOTE:in fn main: resolved expected=text found=f64`
- Probe A (`crit_default_compile_gate`, `route=interp`):
  `SIMPLE_LIB=src timeout 180 /home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple test --no-db test/01_unit/compiler/driver/typecheck_float_text_default_compile_gate_spec.spl`
  Result: `PROBEA_RC=0`, `4 total, 4 passed, 0 failed` (`43,399ms`; replaces prior thor `60s` timeout receipt).

### 4. `interpreter_index_store_leaves_unknown_value_rc71_2026-12-13` (Probe B + Spec Timing)

- Probe B (single-file 3-shape repro on `p4/essentials/simple_cli`, `dd6ad615d4f`, `--mode=interpreter`):
  ```sh
  SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=interpreter timeout 60 \
    /home/yoon/dev/rel100-p4-run/out/linux-x86_64-p4/essentials/simple_cli run --mode=interpreter \
    build/bugclose-p4/index_store_3shape_probe.spl
  ```
  Result: `BUG2_REPRO a=1 b=1 c=9 d=10`, `PROBEB_RC=0`.
- Full SSpec attempts on `p4/essentials/simple_cli`:
  - Via `simple_test_runner --no-db --mode=interpreter` (300s): `exit 124` (cold SCV + parse/HIR startup).
  - Direct `simple_cli run` (`MemoryMax=4G`, `timeout 720`): `interpreter_index_store_value_spec.spl` reached `194/495` HIR modules (`3,576,256 KiB` RSS, `exit 124`); `interpreter_backend_index_store_owned_spec.spl` reached `196/495` HIR modules (`3,536,472 KiB` RSS, `exit 124`).
- Disposition: kept `verification_pending` honestly; `close_evidence` line fixed to distinct `reproducer=test/01_unit/compiler/70.backend/interpreter_index_store_value_spec.spl prevention=test/01_unit/compiler/backend/interpreter_backend_index_store_owned_spec.spl`.

### 5. `linux_phase2_ordinary_runtime_link_undefined_2026-12-17`

- Prevention gate: `sh scripts/check/check-no-shard-build-default.shs` -> `PASS — 68055 file(s) scanned for SIMPLE_PARSE_SHARDING, 4 bootstrap default-mode script(s) checked, default file->obj build mode enforced`.
- `scripts/bootstrap/build-next-phase-ci.shs` fix (`--runtime-bundle core-c-bootstrap` on all platforms) landed pre-squash in `7a26d97c111`.
- Companion `scripts/bootstrap/phase-ladder-step.shs` `build_essentials()` omission merged on `release/1.0.0` in PR `#18615` (`39ca173c91d`).
- Linux Phase 2 (`2d4224fb…`), Phase 3 (`cfc5d872…`), Phase 4 (`303df736…`), and `p4/essentials/simple_cli` (`34ed7da7…`, `1,632/1,632` objects) all linked cleanly with `0` undefined symbols and passed native Hello smoke.
