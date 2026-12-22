# Wave 3 Lane 2 — `verification_pending` Bug Closure & Verification Evidence (2026-12-22)

- **Base SHA (`origin/release/1.0.0`):** `50443f58acfe9fff11511b85e9c9c97757aa3ae1` (post-`#19627`)
- **Host:** Linux `aarch64` (`MemoryMax=4G -p MemorySwapMax=0` per `simple` invocation; one bounded `MemoryMax=8G` retry on `caret_cs_host_alias/main.spl` with `52 GiB` available RAM)
- **Stage 2 (`rc-1.0.0-rc.78` `linux-aarch64` `PHASE=1`):** `bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08` (`--format=native --backend=cranelift`; `--backend=llvm` unavailable in this `rc.78` build)
- **Local Rust seed (`bin/simple`):** SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Summary

| Bug ID | Sev | Outcome | Key Evidence |
|---|---|---|---|
| `match_nil_subpattern_requires_declared_optional_slot_2026-10-24` | P2 | **closed** | `src/plugins/backend_lean/lean_mir_translate.spl:93-102` already retired the `case Ok(_)` workaround (`case Ok(None): pass`); `rc.78` ARM64 native Cranelift ELF probe (derived from `test/fixtures/repro/verify_sweep2/b00_f.spl` with `Res.Ok(None)` constructor while keeping `case Ok(nil):` arm) PASS (`PASS dictvalues`, `PASS dictelem`, `PASS ifstruct`, `PASS oknil`, rc `0`); `match_nil_subpattern_optional_slot_spec.spl` 1/1 PASS; new prevention spec `test/01_unit/compiler/mir/match_nil_subpattern_i64_result_prevention_spec.spl` 2/2 PASS. |
| `caret_cs_host_provider_exports_2026_10_11` | P1 | held (`verification_pending`) | `src/lib/nogc_sync_mut/io.spl:126,173` bind/export `thread_sleep as thread_sleep_ms`; `thread_sleep_ms_spec.spl` 3/3 PASS, `time_ms_console_alias_spec.spl` 3/3 PASS, `console_output_spec.spl` 3/4; `rc.78` Cranelift native compile of `test/fixtures/lib/caret_cs_host_alias/main.spl` passed 139/139 HIR+MIR and 8/8 AOP weave then hit `RC=137` (`MemoryMax=4G`) and `RC=124` (`timeout 180`, `MemoryMax=8G`) in serial Cranelift codegen (`6 uncached module(s)`). |
| `scv_chunk_publication_concurrent_reader_2026-10-05` | P1 | held (`verification_pending`) | `compile_snapshot_publication_gap_spec.spl` 4/4, `compile_snapshot_foreign_staging_prevention_spec.spl` 3/3, `compile_snapshot_bytes_match_spec.spl` 4/4 PASS. `test/04_smoke/native_scv_chunk_publication.spl` ran **63/66** (3 FAIL: `corrupt warm winner rejected`, `corrupt racing winner rejected`, `corrupt winner preserved`) because `scv_compile_snapshot_repair_chunk_v1` now repairs corrupt existing final chunks in place. |
| `a174_aggregate_receiver_provenance_2026_10_16` | P2 | held (`verification_pending`) | `test/01_unit/lib/database/database_core_spec.spl` 37/37 PASS and `test/02_integration/lib/database_core_spec.spl` 35/35 PASS on interpreter; rebuilt native producer verification pending. |
| `gzip_optional_collection_payload_provenance_2026_10_21` | P2 | held (`verification_pending`) | `gzip_header_plain_array_arg_spec.spl` 5/5 and `gzip_decompress_owner_spec.spl` 5/5 PASS; `rc.78` Cranelift native compile of `test/02_integration/compiler/backend/probe_optional_collection_provenance.spl` PASS (`COMPILE_RC=0`), runtime **FAIL** (`RUN_RC=1`: `FAIL optional collection provenance: producer evaluated once per call actual=0 expected=2`). |
| `gzip_untyped_reader_byte_array_text_dispatch_2026_10_21` | P2 | held (`verification_pending`) | Shared native probe exited early (`RUN_RC=1`) on optional collection check before reaching erased reader checks. |
| `stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16` | P1 | held (`verification_pending`) | `core_lexer_receiver_capability_source_spec.spl` 4/4 PASS on interpreter; `rebuilt_stage2_compiler_tests` (`MemoryMax=45G` campaign row) still pending. |
| `native_text_rc3_char_from_code_loop_6x_slower_2026-12-17` | P2 | held (`verification_pending`) | `native_rc_level3_redundancy_spec.spl` 5/5, `named_literal_arg_temp_free_spec.spl` 2/2, `returned_struct_arg_temp_free_spec.spl` 16/16 PASS on interpreter; LLVM native-build qualification of `SIMPLE_NATIVE_TEXT_RC=3` pending (`rc.78` `PHASE=1` has no LLVM backend). |

## Exact Commands Run

- Interpreter specs: `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 bin/simple test <spec> --mode=interpreter`
- Smoke test: `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 bin/simple run test/04_smoke/native_scv_chunk_publication.spl` (`checks=66 failures=3`)
- `rc.78` native Cranelift probes: `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout <60|90|180> $RC78 compile <src> --format=native --backend=cranelift -o <out>` (plus one `MemoryMax=8G` retry on `caret_cs_host_alias/main.spl` -> `RC=124`).
  - `b00_f.spl` (unmodified): `COMPILE_RC=1` (`nil outside unsafe into optional payload slot` at line 25 `Res.Ok(nil)`).
  - `b00_f.spl` (constructor changed to `Res.Ok(None)`, keeping `case Ok(nil):` arm): `COMPILE_RC=0`, `RUN_RC=0` (`PASS oknil`).
  - `probe_optional_collection_provenance.spl`: `COMPILE_RC=0`, `RUN_RC=1` (`producer evaluated once per call actual=0 expected=2`).
  - `caret_cs_host_alias/main.spl`: 139/139 HIR+MIR + 8/8 AOP weave OK; `RC=137` (`4G`), `RC=124` (`8G`, `timeout 180`) in serial Cranelift codegen.
