# Evidence Report: P1 TODO `#751` — Cranelift Stage-2 Native Row (`native_crossmodule_result_u8`) — 2026-12-30

- **Base commit (`source_sha`):** `ac03038f3bd357a167743a55d68092cbde6c1bb0` (`release/1.0.0`)
- **Worktree:** `/home/yoon/dev/wt-rel100-c3-todo751-clif`
- **Branch:** `work/rel100-c3-todo751-clif-20261230`
- **Environment:** `linux_aarch64_gb10` (`aarch64-unknown-linux-gnu`)
- **Compiler & Seed Binaries Evaluated:**
  - **Stage-2 self-hosted binary (`STAGE2_POST22418`):** `/home/yoon/.cache/vp-close-20261230/stage23-post22418/stage2/bin/simple`
    - **SHA-256:** `cb46045323563d3e70998e62279b42f62572ce9f844e3bd8fe45ae3c9cb8aafe` (`85,173,304` bytes)
    - **Built from source SHA:** `90806e7249a567f323b3fb809fcfbc040feb6f65`
    - **Producer seed SHA-256:** `51b7ebdc52b210aafb579d8d81ad8dba612dc15b8268a9887d96ad07c77ac6bf` (`/home/yoon/.cache/vp-close-20261230/stage23-post22418/cargo-target/bootstrap/simple`)
    - **K1 composition linked:** `src/compositions/kernel_llvm` + `src/compositions/core_host_slim` (LLVM-only K1 policy `"llvm"`, slim-core CLI)
  - **Rust bootstrap seed (`RUST_SEED`):** `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple`
    - **SHA-256:** `60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21` (`132,702,512` bytes)
- **Tracking / Pack Guardrail:** Neither `doc/08_tracking/todo/todo_db.sdn` nor `config/build/carbon_lib_packs.sdn` was modified in this worktree (coordinator single-writer policy).

---

## 1. PR `#22444` Ancestry Check on `STAGE2_POST22418`

- **Command:**
  ```bash
  git -C /home/yoon/dev/wt-rel100-c3-todo751-clif merge-base --is-ancestor a45eaecc90e161818847dd220a044edbb861f71e 90806e7249a567f323b3fb809fcfbc040feb6f65
  ```
- **Result:** **`exit=0` (`IS_ANCESTOR=YES`)**
  - PR `#22444` merge commit `a45eaecc90e161818847dd220a044edbb861f71e` (inner commit `8034aef5e2b2f`, unifying Cranelift `Foreign`/`Runtime` `i8` helper signatures for `rt_typed_words_u64_push` / `rt_typed_bytes_u8_push` and qualifying `test/fixtures/native_crossmodule_result_u8/main.spl`) **is an ancestor** of `90806e7249a567f323b3fb809fcfbc040feb6f65`, from which `STAGE2_POST22418` (`cb46045323563d3e70998e62279b42f62572ce9f844e3bd8fe45ae3c9cb8aafe`) was built.

---

## 2. Summary Matrix of Verification Runs

| Target / Spec | Lane / Producer | Exit Code | Output / Verdict | Wall Time | User / Sys CPU | Peak RSS (`time -v`) | Output Artifact SHA-256 & Size |
|---|---|---|---|---|---|---|---|
| `test/fixtures/native_crossmodule_result_u8/main.spl` (build) | `STAGE2_POST22418` `native-build --backend llvm` | `0` | Linked `native_crossmodule_result_u8_llvm` (`6` modules, `5` `.o`) | `1:41.30` (`101.30s`) | `52.74s` / `9.63s` | `657,588 KiB` | `1f548d2e0d092323e3529f25e7a65f4f4d74949435bdc4846a9d62871ebcde5b` (`288,320` B) |
| `native_crossmodule_result_u8_llvm` (run) | Native ARM64 ELF (`--backend llvm`, `core-c-bootstrap`) | **`0`** | **`result-u8-ok`** (all 23 cross-module checks PASS) | `0:00.00` (`<10ms`) | `0.00s` / `0.00s` | `1,656 KiB` | `1f548d2e0d092323e3529f25e7a65f4f4d74949435bdc4846a9d62871ebcde5b` |
| `test/fixtures/native_crossmodule_result_u8/main.spl` (build) | `STAGE2_POST22418` `native-build --backend cranelift` | `1` | `BUILD-MODE-E-CAPABILITY: requested backend 'cranelift' is not available in this compiler binary; pass --backend=llvm` | `0:53.90` (`53.90s`) | `38.48s` / `7.69s` | `2,163,320 KiB` | *(refused fail-closed; `kernel_llvm` binary)* |
| `test/fixtures/native_crossmodule_result_u8/main.spl` (build) | Pure-Simple `CompilerDriver` + `CraneliftCodegenAdapter` (`kernel_llvm_cranelift`, via `rust_seed --mode=interpreter`) | **`0`** | `CLIF_DRIVER6_OK` — compiled all `6` modules via `backend=cranelift` (`5` Cranelift `.o` + `1` facade) & linked | `27:02.01` (`1,622.01s`) | `1,555.90s` / `20.11s` | `3,197,840 KiB` | `956c6bda6f20062d82a943b3c2e27bff4f60358d7257a901193431f8b06f71c4` (`292,536` B) |
| `native_crossmodule_result_u8_clif` (run) | Native ARM64 ELF (`--backend cranelift`, `core-c-bootstrap`) | **`0`** | **`result-u8-ok`** (all 23 cross-module checks PASS) | `0:00.00` (`<10ms`) | `0.00s` / `0.00s` | **`1,620 KiB`** | `956c6bda6f20062d82a943b3c2e27bff4f60358d7257a901193431f8b06f71c4` |
| `negative_float_literal_parser_utils_spec.spl` | `STAGE2_POST22418` `test` | `2` | `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary` | `1:12.09` (`72.09s`) | `64.08s` / `4.08s` | `2,747,188 KiB` | N/A |
| `negative_float_literal_parser_utils_spec.spl` | `rust_seed --mode=interpreter` (`SIMPLE_LIB=src`) | **`0`** | **`7/7 PASS`** (`declared>=7 executed=7 passed=7 failed=0`) | `0:03.06` (`3.06s`) | `2.20s` / `0.58s` | `360,180 KiB` | N/A |
| `cranelift_foreign_runtime_i8_collision_spec.spl` | `STAGE2_POST22418` `test` | `2` | `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary` | `0:05.23` (`5.23s`) | `3.86s` / `1.00s` | `606,892 KiB` | N/A |
| `cranelift_foreign_runtime_i8_collision_spec.spl` | `rust_seed --mode=interpreter` (`SIMPLE_LIB=src`) | **`0`** | **`2/2 PASS`** (`declared>=2 executed=2 passed=2 failed=0`) | `0:35.35` (`35.35s`) | `30.98s` / `3.82s` | `2,788,928 KiB` | N/A |

---

## 3. Root-Cause Diagnosis: Why `STAGE2_POST22418` Refused `--backend=cranelift` vs Pure-Simple `CraneliftCodegenAdapter` AOT Passing `100%`

### 3.1 `STAGE2_POST22418` (`cb460453...`) Composition Analysis
1. Inspection of `/home/yoon/.cache/vp-close-20261230/stage23-post22418/build_s2.sh` (lines 78–95) confirmed `STAGE2_POST22418` was compiled with:
   ```bash
   --source src/compositions/kernel_llvm \
   --source src/compositions/cuda_static \
   --source src/compositions/core_host_slim
   ```
2. `src/compositions/kernel_llvm/compiler/driver/bootstrap_k1_selected.spl` binds K1 policy `"llvm"` (`[BackendKind.Interpreter, BackendKind.Llvm]`, intentionally omitting `BackendKind.Cranelift` so `core-c-bootstrap` / LLVM-only kernels link zero `rt_cranelift_*` / `spl_cranelift_*` FFI symbols; confirmed via `nm -g` on `stage2/bin/simple`).
3. Consequently, inside `STAGE2_POST22418`, `k1_cranelift_runtime_available_v1()` (`src/compiler/70.backend/backend/static_backend_registry.spl:132`) returns `false`, and `build_mode_resolve_v1` (`src/compiler/00.common/build_mode_resolver.spl:659`) **correctly fails closed** with:
   ```text
   Error: BUILD-MODE-E-CAPABILITY: requested backend 'cranelift' is not available in this compiler binary; pass --backend=llvm
   ```
   This refusal is enforced by `test/01_unit/compiler/driver/cranelift_capability_probe_prevention_spec.spl` and is a build-composition property of `stage23-post22418`, **not** a bug in `src/compiler/70.backend/backend/cranelift*` or `src/runtime/`.
4. Similarly, `src/compositions/core_host_slim` omits optional Stage-5 subcommands such as `test`, causing `STAGE2_POST22418 test ...` to fail closed with `CORE-E-OPTIONAL-TOOL` (`exit=2`).

### 3.2 End-to-End Pure-Simple `CraneliftCodegenAdapter` AOT Verification on `native_crossmodule_result_u8`
To verify whether **any** compilation, linking, ABI, or runtime defect remains in `src/compiler/70.backend/backend/cranelift*` or `src/runtime/` on `ac03038f3bd357a167743a55d68092cbde6c1bb0`, we drove the full pure-Simple AOT pipeline (`compositions.kernel_llvm_cranelift.compiler.driver.bootstrap_k1_selected.install_selected_k1_backend_table_v1()` + `aot_native_project_with_backend_fixed_v2(..., backend: "cranelift")` with `SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap` and `SIMPLE_NATIVE_BUILD_MODE=one-binary`) across the complete 6-module closure of `test/fixtures/native_crossmodule_result_u8/main.spl`:

1. `test/fixtures/native_crossmodule_result_u8/main.spl`
2. `test/fixtures/native_crossmodule_result_u8/provider.spl`
3. `src/lib/nogc_async_mut/path.spl` *(objectless export facade)*
4. `src/lib/nogc_sync_mut/path.spl`
5. `src/lib/common/path_pure.spl`
6. `src/lib/common/str_search_pure.spl`

- **Codegen outcome:** `CraneliftCodegenAdapter` emitted all `5` non-facade ARM64 ELF relocatable `.o` objects cleanly (`0` verifier errors, `0` `rt_typed_words_u64_push` / `rt_typed_bytes_u8_push` signature collisions).
- **Link outcome:** `clang -fuse-ld=lld` linked all `5` Cranelift `.o` objects against `core-c-bootstrap` (`runtime_prof_sample.o`, `libsimple_rt.a`, `simple_entry.o`) with `0` undefined symbols into `native_crossmodule_result_u8_clif` (`292,536` bytes, SHA-256 `956c6bda6f20062d82a943b3c2e27bff4f60358d7257a901193431f8b06f71c4`).
- **Runtime outcome:** Executing `native_crossmodule_result_u8_clif` natively on `aarch64-unknown-linux-gnu` exited `0` and printed `result-u8-ok` (`Max RSS: 1,620 KiB`), exercising and passing all 23 cross-module checks:
  - Cross-module `Result<[u8], BytesError>` `Ok`/`Err` `?` propagation (`forward_load_bytes`, `forward_fail_bytes`)
  - Signed/unsigned `u64` (`0x8000000000000000u64`) vs `i64` and `f64` (`9223372036854775808.0`) comparisons, division, remainder, and shifts (`cross_target_arithmetic_ok`)
  - `Option.map` single-evaluation (`cross_target_option_map_once_ok`), `.?` existence binding, `text?` unwrap interpolation
  - Value-struct copy vs class shared-reference semantics (`cross_target_nested_copy_ok`) and class `[i64]` field aliasing + imported zero-arg method receiver (`cross_target_class_array_ok`)
  - `[bool]` / `[text]` interpolation, `u8` bitmask conditional interpolation, `std.path` (`path_join`, `normalize`, `relative_to`)
  - UTF-8 `char_code_at`, slice indexing, `for ch in sample`, `i64.chr()` / `to_char()` vs UFCS / struct-method disambiguation
  - Module-level initializer ordering (`i64`, `f32`, `f64`, interpolated `text`)
  - Multi-value `(i64, i64, bool)` tuple return register preservation and `u32` loop-call survival
  - Enum equality, payload equality, mixed `Foreign` + `Runtime` `[u64]` / `[u8]` push helpers (`rt_typed_words_u64_push`, `rt_typed_bytes_u8_push`), and cross-module `rt_enum_id` identity (`cross_target_enum_field_equality_ok`, `cross_target_enum_type_identity_ok`)

**Conclusion on code changes:** Zero compiler or runtime source edits were needed; all `src/compiler/70.backend/backend/cranelift*` and `src/runtime/` paths pass `native_crossmodule_result_u8` end-to-end without error.

---

## 4. Audits & Carbon Pack Version Check

- `sh scripts/build/build-carbon-libs.shs --check-versions --base ac03038f3bd357a167743a55d68092cbde6c1bb0`:
  - **`version_bump_required: 0`** (no `src/` files modified; only this evidence document added under `doc/08_tracking/evidence/`).
- `sh scripts/audit/direct-env-runtime-guard.shs --working`: **`STATUS: PASS`**
- `sh scripts/audit/direct-env-runtime-guard.shs --staged`: **`STATUS: PASS`**
- `find doc/06_spec -name '*_spec.spl' | wc -l`: **`0`**

---

## 5. Proposed `todo_db.sdn` Receipts & Honest Status Recommendation for `#751`

### Proposed `todo_acceptance_receipts` Rows (for single-writer coordinator)
1. **Stage-2 native LLVM row (`STAGE2_POST22418`):**
   - `criterion_id`: `crit_751_native_crossmodule_llvm_clif`
   - `verdict`: `pass`, `executed_count`: `1`, `environment_id`: `linux_aarch64_gb10`, `execution_mode`: `native`, `backend`: `llvm`, `stage`: `stage2`
   - `source_sha`: `ac03038f3bd357a167743a55d68092cbde6c1bb0`
   - `compiler_sha256`: `cb46045323563d3e70998e62279b42f62572ce9f844e3bd8fe45ae3c9cb8aafe`
   - `evidence_ref`: `doc/08_tracking/evidence/rel100_c3_todo751_cranelift_stage2_2026-12-30.md (Stage-2 LLVM native-build rc=0, binary sha256=1f548d2e0d092323e3529f25e7a65f4f4d74949435bdc4846a9d62871ebcde5b, run rc=0 stdout=result-u8-ok)`
2. **Pure-Simple `CraneliftCodegenAdapter` native AOT row (`kernel_llvm_cranelift` via `rust_seed --mode=interpreter`):**
   - `criterion_id`: `crit_751_native_crossmodule_llvm_clif`
   - `verdict`: `pass`, `executed_count`: `1`, `environment_id`: `linux_aarch64_gb10`, `execution_mode`: `native`, `backend`: `cranelift`, `stage`: `seed`
   - `source_sha`: `ac03038f3bd357a167743a55d68092cbde6c1bb0`
   - `compiler_sha256`: `60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`
   - `evidence_ref`: `doc/08_tracking/evidence/rel100_c3_todo751_cranelift_stage2_2026-12-30.md (pure-Simple CraneliftCodegenAdapter 6-module AOT rc=0, binary sha256=956c6bda6f20062d82a943b3c2e27bff4f60358d7257a901193431f8b06f71c4, run rc=0 stdout=result-u8-ok; cranelift_foreign_runtime_i8_collision_spec 2/2 PASS)`
3. **Parser utility SSpec row (`rust_seed --mode=interpreter`):**
   - `criterion_id`: `crit_751_neg_float_parser_spec`
   - `verdict`: `pass`, `executed_count`: `7`, `environment_id`: `linux_aarch64_gb10`, `execution_mode`: `interpreter`, `backend`: `rust_seed`, `stage`: `seed`
   - `source_sha`: `ac03038f3bd357a167743a55d68092cbde6c1bb0`
   - `compiler_sha256`: `60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`
   - `evidence_ref`: `doc/08_tracking/evidence/rel100_c3_todo751_cranelift_stage2_2026-12-30.md (negative_float_literal_parser_utils_spec 7/7 PASS)`

### Status Recommendation for `#751`: **`verification_pending`** (do **not** mark `closed` yet)
- **Why not `closed` yet:** `#751`'s acceptance criterion `crit_751_native_crossmodule_llvm_clif` specifies policy `stage4_native_llvm_cranelift` (`all_required_routes`, primary selector `stage=stage4`, blocker `todo:725`). While `STAGE2_POST22418` (`cb460453...`) qualifies the self-hosted Stage-2 `--backend=llvm` row natively (`result-u8-ok`, `exit=0`), `STAGE2_POST22418` was linked with `src/compositions/kernel_llvm` (LLVM-only) rather than `src/compositions/kernel_llvm_cranelift`. Thus a self-hosted Stage-2/Stage-4 compiler binary built with `--source src/compositions/kernel_llvm_cranelift` has not yet emitted the `--backend=cranelift` row natively as a self-hosted binary (and historic `fail` receipts in `todo_acceptance_receipts` still require superseding under §9).
- **Why `verification_pending` is appropriate:** All compiler, runtime, ABI, and fixture code for `#751` is complete and proven working end-to-end on native ARM64 binaries produced by both pure-Simple LLVM (`1f548d2e...`, `exit=0`, `result-u8-ok`) and pure-Simple `CraneliftCodegenAdapter` (`956c6bda...`, `exit=0`, `result-u8-ok`), plus `7/7` and `2/2` unit specs. Only final execution on a `kernel_llvm_cranelift`-linked self-hosted compiler binary remains.

---

## Perf / Memory / Storage Impact

1. **Perf (CPU / Latency):**
   - **No source changes to compiler/runtime hot paths** (`0` lines changed in `src/`), so zero compile-time or runtime regression.
   - **Native execution latency parity:** Both native ARM64 executables (`native_crossmodule_result_u8_llvm` and `native_crossmodule_result_u8_clif`) complete all 23 cross-module test suites in `<10 ms` (`0:00.00` wall, `0.00s` user, `0.00s` sys).
   - **Compile speed comparison:** Native self-hosted `STAGE2_POST22418 --backend llvm` compiled and linked the 6-module closure cold in `101.30s` wall (`52.74s` user), vs `1,622.01s` wall when driving pure-Simple `CompilerDriver` + `CraneliftCodegenAdapter` through `rust_seed --mode=interpreter` (~16x native self-hosted speedup over tree-walk interpretation of `CompilerDriver`).
2. **Memory (RSS / Allocations):**
   - **Compiled output runtime RSS:** Cranelift-compiled `native_crossmodule_result_u8_clif` peaked at **`1,620 KiB` RSS** (`125` minor page faults, `0` major faults), matching/slightly below LLVM-compiled `native_crossmodule_result_u8_llvm` at **`1,656 KiB` RSS**.
   - **Compiler/spec peak RSS (`/usr/bin/time -v`):**
     - `STAGE2_POST22418 native-build --backend llvm`: `657,588 KiB`
     - `rust_seed --mode=interpreter negative_float_literal_parser_utils_spec.spl`: `360,180 KiB`
     - `rust_seed --mode=interpreter cranelift_foreign_runtime_i8_collision_spec.spl`: `2,788,928 KiB`
     - `rust_seed --mode=interpreter` driving 6-module pure-Simple `CraneliftCodegenAdapter` AOT build: `3,197,840 KiB` (codegen phase stabilized at `rss_mib=2138`, no unbounded growth).
3. **Storage (Disk / Cache Footprint):**
   - **Binary size parity:** `native_crossmodule_result_u8_clif` is `292,536` bytes (`285.7 KiB`) vs `native_crossmodule_result_u8_llvm` at `288,320` bytes (`281.6 KiB`, `+1.46%`).
   - **Cleanup verified:** Zero untracked or temporary artifacts left in `/home/yoon/dev/wt-rel100-c3-todo751-clif` (`build/scv` cleaned) or `/tmp` (`/tmp/simple_entry_3922080` cleaned); intermediate scratch caches removed.
