# Wave C Lane 1 Evidence — SMF Host Symbol Table PR 2 of 2 (`smf_host_table_unrooted_runtime_members_2026-12-24`)

- **Date:** 2026-12-31
- **Branch:** `work/rel100-wC-lane1-smf-pr2` (based on `origin/release/1.0.0` `2bbe5ed37da34a9aa24b6a9daa942b0864bf93a3`)
- **Admitted Pure-Simple Stage-2 LLVM Binary (read-only):**
  - Path: `/home/yoon/dev/wt-rel100-wA-lane2/build/stage2_wA_out/stage2/x86_64-unknown-linux-gnu/simple`
  - `candidate_sha256`: `1aed22cae2235f79d362abee32df26226efde3fcecbfc0f3353f085d2e264019`
  - `stage2-provenance`: `pure-simple`, `stage2-sanity`: `pass`, `source_sha`: `e3324a8912efc840fcb595ccfafe6a167b93d619` (includes PR 1 selective `--whole-archive` around `libsimple_rt.a` in `native_linking.spl`)

## Summary of PR 2 Changes

1. **`src/compiler/99.loader/smf_mmap_native.spl`**: Removed the manual `native_host_runtime_member_roots` workaround and its 8 dummy `extern fn` link roots. `native_host_symbol_address` now delegates directly to `spl_host_symbol_address_v1`; link-time archive retention is handled selectively by `native_linking.spl` (`--whole-archive` around `libsimple_rt.a` whenever an input object references `spl_host_symbol_address_v1`, with `--gc-sections` discarding unreferenced functions).
2. **`scripts/check/check-smf-host-symbol-table.shs`**: Removed `PROFILE_ONLY` exclusion and updated `refresh_absent` so all defined symbols in the SDK `core-c-bootstrap` `libsimple_rt.a` archive are offered in the host symbol table.
3. **`scripts/check/check-smf-image-native.shs`**: Updated `--check-table` failure guidance to reference selective `--whole-archive` instead of manual roots.
4. **`scripts/check/smf_host_symbol_absent_elf.txt`**: Refreshed against the Stage-2 `core-c-bootstrap` `libsimple_rt.a` archive without `PROFILE_ONLY`.
   - Total candidate names: **3,238**
   - Offered names in `src/runtime/runtime_alloc_observer.c`: **1,615 -> 2,074** (+459 net; **+512** newly offered across all 9 previously-unrooted runtime archive members plus newly defined `runtime_native.o`/`runtime_core_host_services.o` symbols; **-53** newly absent names genuinely undefined in `core-c-bootstrap`: 12 `rt_cocoa_*`, 14 `rt_win32_*`, 8 `rt_winit_buffer_*`, 19 MIR allow-list `rt_value_*`/`rt_collection_get`/`rt_dict_has`/`rt_object_field_get`/`rt_string_hash`, each annotated with an explicit reason).
   - Absent names: **1,623 -> 1,164**; unannotated count dropped **1,585 -> 1,049** (monotonic ratchet satisfied, zero `# NEW` entries).
5. **`src/runtime/runtime_alloc_observer.c`**: Updated header comment and regenerated the table via `sh scripts/check/check-smf-host-symbol-table.shs --generate` (**2,074** rows).
6. **`test/01_unit/compiler/loader/smf_host_table_no_manual_roots_prevention_spec.spl`**: Added prevention spec asserting no manual roots in `smf_mmap_native.spl`, no `PROFILE_ONLY` in `check-smf-host-symbol-table.shs`, `check-smf-host-symbol-table.shs` PASS, and presence of representative symbols from all 9 previously-unrooted archive members in `runtime_alloc_observer.c` (and absence from `smf_host_symbol_absent_elf.txt`).

## Newly Offered Breakdown (All 9 Previously-Unrooted Members + 2 Core Members = 512 Names)

| Archive Member | Newly Offered | Representative Symbol |
|---|---:|---|
| `runtime_dynload.o` | 237 | `rt_cuda_available` |
| `runtime_cranelift_bridge_stub.o` | 78 | `rt_cranelift_aot_define_function` |
| `runtime_cache_host_authority_v1.o` | 57 | `rt_cache_daemon_route_v1` |
| `runtime_native.o` | 54 | `rt_compile_to_native` |
| `runtime_https_openssl_core.o` | 35 | `rt_tls_client_close` |
| `platform_async_driver.o` | 25 | `rt_driver_backend_name` |
| `counterpart_abi_runtime.o` | 9 | `rt_counterpart_close` |
| `runtime_core_exports.o` | 7 | `rt_mkdir` |
| `runtime_retained_private_credential_v1.o` | 6 | `rt_retained_private_credential_close_v1` |
| `runtime_wire_hex.o` | 2 | `rt_hex_to_wire`, `rt_wire_to_hex` |
| `runtime_core_host_services.o` | 2 | `rt_browser_http_job_cancel` |

## Verification Results

### 1. Link-Profile Verification (`core-c-bootstrap` and `ordinary`, with `-z defs`)
- Stage-2 `native-build --backend llvm --runtime-bundle core-c-bootstrap --entry src/app/smf_run/main.spl` automatically wrapped `libsimple_rt.a` with `--whole-archive ... --no-whole-archive` in `ld.lld` and linked cleanly.
- Direct `-z defs` verification with the new 2,074-name `runtime_alloc_observer.o`:
  - `core-c-bootstrap` `libsimple_rt.a` (`--whole-archive --gc-sections -z defs`): **PASS**, `spl_host_symbol_address_v1` resolved **10/10** representative symbols.
  - `ordinary` `libsimple_rt.a` (`--whole-archive --gc-sections -z defs`): **PASS**, zero undefined symbol errors (`8/10` resolved; the 2 core-c-only symbols resolve cleanly to weak-undefined `0` and trap by name if called).

### 2. Binary Size Impact (`simple_smf_run`, `core-c-bootstrap`)
- Unstripped: `2,892,800` bytes (baseline, 1,615 names) -> `3,170,928` bytes (PR 2, 2,074 names; `+278,128` bytes).
- Stripped: `1,961,752` bytes (baseline) -> `2,196,720` bytes (PR 2; `+234,968` bytes / `+229 KiB`).

### 3. Host Symbol Table & Full Native SMF Acceptance Suite
- `sh scripts/check/check-smf-host-symbol-table.shs`:
  `PASS — 2074 name(s) checked, src/runtime/runtime_alloc_observer.c matches the standard library externs and the backend's emitted names`
- `sh scripts/check/check-smf-image-native.shs --check-table <simple_smf_run_pr2_core>`:
  `PASS — 2074 listed name(s) checked, each has an address in build/wC_smf_test/simple_smf_run_pr2_core`
- `sh scripts/check/check-smf-image-native.shs --runner <simple_smf_run_pr2_core> --compiler <Stage-2>`:
  `PASS — 22 check(s): 14 programs compiled to SMF and run natively; name table, library, wrong-architecture, damaged and code-only files checked`

### 4. Live Before/After Loaded SMF Reproducer
Compiled a real `.spl` program calling `rt_wire_to_hex("hi", 2)`, `rt_hex_to_wire(h)`, `rt_mkdir(...)`, and `rt_cuda_available()` to `.smf` via Stage-2:
- Baseline `simple_smf_run` (pre-PR 2): `error: runtime symbol rt_wire_to_hex is not offered to loaded code`, exit `1`.
- PR 2 `simple_smf_run` (post-PR 2): `unrooted hex=6869 wire=hi mk=0 cuda=0`, exit `0`, directory created on disk.

### 5. Automated Specs & Semantic Check
- `test/01_unit/compiler/backend/smf_host_table_rt_whole_archive_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/loader/smf_host_table_no_manual_roots_prevention_spec.spl`: **3/3 PASS** (both Stage-2 native run and interpreter mode)
- Stage-2 `check src/compiler/99.loader/smf_mmap_native.spl`: **OK** (complete syntax and semantic coverage)
