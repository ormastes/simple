# Fresh P4b (`0cab0412...`) + Stage-5 `simple_smf_run` P1 Closure Evidence — Batch V40 (2026-12-29)

- **Host:** Linux `x86_64` (`linux_x86_64`)
- **Compiler (`P4b`):** `bin/simple` (`sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`, `54,234,432` bytes)
- **Unstripped Stage-5 `simple_smf_run` (`--profile=dev --debug-info=none --no-strip SIMPLE_LINKER=lld`):** `1,752,872` bytes, `sha256=5d983d9a386c60eecff75dbc1aec6acb8e8fda3b72aadc87472c54e38396d059`
- **Stripped Stage-5 `essentials/simple_smf_run`:** `1,305,384` bytes, `sha256=27efa9956f8d89dc5f3533bbf92ba7e7711cabc2f48df5ebfe6ff2f2ac75d94a`

## Closed P1 Bugs (4)

### 1. `smf_default_code_only_drops_relocations_and_data_2026-12-24` (P1)
### 2. `smf_loader_cannot_resolve_runtime_symbols_2026-12-24` (P1)
### 3. `smf_loader_exec_write_copies_tagged_slots_2026-12-24` (P1)
- **Exact `blk_r3c_smf_x86_64_20261225` gate verified live on `linux_x86_64`:**
  - Command: `SIMPLE_LIB=src sh scripts/check/check-smf-image-native.shs --runner /tmp/simple_smf_run_v6_dev --compiler $P4B`
  - Result: **`PASS — 22 check(s): 14 programs compiled to SMF and run natively; name table, library, wrong-architecture, damaged and code-only files checked`** (`rc=0`).
  - `name table`: **PASS — 1532 listed name(s) checked, each has an address**.
  - All 14 native SMF programs executed cleanly: `a` (`exit=3`), `b` (`hello-sdk`), `c` (`exit=42`), `d` (`n 4`), `main` (`smf 42`, `exit=3`), `two` (`hello-sdk`), `gen` (`gen 3 y 40`), `init` (`init 40 14 7`), `lazy` (`lazy 42`), `lazycall` (`exit=1`, `before`), `sha` (`ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad`), `anylt` (`anylt 3 apple`), `lib` (`exit=1`), `initfail` (`exit=1`), plus `wrong architecture` (`exit=1`) and `damaged (truncated/half/empty)` (`exit=1`).
  - Stripped `essentials/simple_smf_run` (`27efa995...`) also passed all 21/21 runtime execution checks identically.
  - Existing specs: `test/01_unit/compiler/loader/smf_image_exec_spec.spl`, `test/01_unit/compiler/driver/smf_multipart_packaging_spec.spl`.

### 4. `bootstrap_scv_literal_brace_source_identity_2026_10_12` (P1, `common`, `reviewed`)
- `scripts/bootstrap/tests/product-scv-auxiliary-test.shs`: **41/41 PASS** (`rc=0`) on `linux_x86_64`.
- Full Phase 4a (`simple-debug` + 9 debug dynlibs), Phase 4b (`simple` + 9 release dynlibs), and **all 9/9 Stage 5 essential tools** (`simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`, `simple_provider`, `simple_build_progress`, `simple_dynsmf_status`, `simple_lint`, `simple_smf_run`) compiled through canonical SCV snapshots (`build/scv/snapshots/scv-revision-v2-*`) + `scripts/check/check-slim-core-acceptance.shs` **PASS** (`rc=0`).
- Existing specs: `test/03_system/compiler/build_perf/scv_incremental_admission_spec.spl`, `test/03_system/compiler/incremental/scv_tldr_postbuild_acceptance_spec.spl`.
