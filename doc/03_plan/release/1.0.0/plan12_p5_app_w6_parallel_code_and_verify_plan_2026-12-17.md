# Plan 12 Wave `P5A-W6` — Parallel Code Fixes, Runtime Capsule Link, Verification & DB Closures

- **Date:** 2026-12-17
- **Baseline:** `origin/release/1.0.0` @ `499f21ecbda7413d02e802e28b53f5337e08cd85`
- **Parent Plan / Inventory:** [plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn](plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn)
- **Completion Report:** [plan12_p5_app_linux_qemu_closure_completion_2026-12-16.md](../../../09_report/release/plan12_p5_app_linux_qemu_closure_completion_2026-12-16.md)

---

## 1. Parallel Lane Design (`L1`–`L4` Isolated Detached Worktrees)

| Lane | Worktree | Scope | Primary Targets |
|---|---|---|---|
| **L1** | `/home/yoon/dev/simple-wt-p5-w6-L1` | Pure-Simple fixes eliminating `text as i64` runtime cast traps + modernized dual SSpecs + `.md` manuals | `src/lib/nogc_sync_mut/tooling/regex_nfa.spl` (`regex_engine_no_spl_candidate_verify_api_2026-06-15`), `src/lib/nogc_sync_mut/db/dbfs_engine/sql_parser.spl` (`linux_secure_server_perf_runtime_blockers_2026-08-14`) |
| **L2** | `/home/yoon/dev/simple-wt-p5-w6-L2` | Extend `core-c-bootstrap` capsule (`runtime_core_io_exports.c`), attempt native `simple_mcp_server` link on `GH-RC74`, diagnose `dist_build_issued_root_authority_2026-09-27` native vs `STAGE2` | `scripts/check/build-core-c-bootstrap-runtime-capsule.shs`, `P5-S2` MCP native/stdio/mcpgdb cluster, `dist_build_issued_root_authority_2026-09-27` |
| **L3** | `/home/yoon/dev/simple-wt-p5-w6-L3` | Audit & execute SPKC P3 atomic journal (`node --test`) and `package_registry` acceptance specs (`STAGE2` + `GH-RC74`) against exact criteria | `todo:1401`, `todo:782`, `todo:784`, `todo:785`, `todo:786` |
| **L4** | `/home/yoon/dev/simple-wt-p5-w6-L4` | Diagnose & fix `sdn_tuple_receiver_spec` (`stage2_mcp_mir_sdnvalue_optional_receiver_type_loss_2026-12-14` + `todo:1447`), `light_daemon.spl` env override (`test_daemon_freezes_env_binary_override_dead_2026-08-02`), and JS engine DOM/BOM specs | `src/lib/common/sdn/`, `src/app/test_daemon/`, JS specs |

---

## 2. Guardrails & Verification Checklist
- Frozen 15 repo-split prefixes (`config/check/frozen_migrated_sources.sdn`), 9 protected bootstrap scripts (`config/check/bootstrap_protected_scripts.sdn`), frozen `doc/08_tracking/bug/bug_db.sdn`, and 4 foreign-claimed TODOs (`377, 752, 972, 1106`) untouched.
- Any modified `src/**/*.spl` checked against `check-primitive-api-added`, `check-nil-outside-unsafe-added`, `check-continuity-proven-setters`, `check-text-len-unit-mix`, and `direct-env-runtime-guard`.
- Every new `test/<rel>_spec.spl` paired with 1:1 `doc/06_spec/<rel>_spec.md` (`find doc/06_spec -name '*_spec.spl' | wc -l == 0`).
- Every bug closed carries `close_evidence reproducer=<a_spec.spl> prevention=<b_spec.spl>`, Tracking v2 `reviewed` + `acceptance_receipts` + `disposition`, and non-truncating `.md` update; every `.sdn` file resealed via `reseal-sdn-crc32.shs`.

---

## 3. Outcomes Recorded Post-Integration
- **L1 (`f420c7d7ea` -> `9fffa0d6512`):**
  - Fixed pure-Simple `text as i64` casts in `src/lib/nogc_sync_mut/tooling/regex_nfa.spl`, `regex_utils.spl`, and `src/lib/nogc_sync_mut/db/dbfs_engine/sql_parser.spl`.
  - Modernized `test/01_unit/app/tooling/regex_utils_spec.spl` (`7/7 PASS` on `STAGE2-97F762A`) and added `test/01_unit/app/tooling/regex_candidate_verify_range_prevention_spec.spl` (`4/4 PASS`) + manual `doc/06_spec/01_unit/app/tooling/regex_candidate_verify_range_prevention_spec.md`.
  - Closed `bug:regex_engine_no_spl_candidate_verify_api_2026-06-15` (`status=closed`, `bug_disposition=fixed`, `close_evidence` dual passing specs).
  - Unblocked `pure_sql_select_cache_spec.spl` Ex1 (`sql_parser.spl:264` fixed); recorded remaining `STAGE2` `rt_file_atomic_write` / `libssl-dev` / host-tool blockers on `linux_secure_server_perf_runtime_blockers_2026-08-14`.
- **L2 (`dcabf8e25c` -> `f05ee905f62`):**
  - Extended `scripts/check/build-core-c-bootstrap-runtime-capsule.shs` with `runtime_core_io_exports.c` (`79/79` checks PASS, `0` symbol overlap, `libsimple_runtime.a` sha256 `e3a92f0d75886a6247e09dee539589f0c73e48820b0c13054e5e9f913777787b`, `core_c_bootstrap_runtime_capsule_contract_spec.spl` `6/6 PASS`).
  - Built and linked native `simple_mcp_server` via `GH-RC74` + extended capsule (`393` objects, `2,483,200` bytes, sha256 `120408639fdd9e8165eaf75af5ff4d417a3042944761110e1f4312b620c982ec`, `--probe` `189` tools `RC=0`, stdio JSON-RPC `initialize` + `tools/list` + `shutdown` `RC=0`).
  - `mcp_stdio_integration_spec.spl`: `12/16` (diagnosed `editor.read_buffer` `SIGSEGV` under `SIMPLE_MCP_REQUEST_SCOPE=1` in `main_editor_tools.spl:28`; `SIMPLE_MCP_REQUEST_SCOPE=0` passes `RC=0`, `STDOUT_LEN=35193`).
  - `mcpgdb` specs: `gdb_mi_receipts_v1_spec.spl` (`5/5 PASS`) and `mcpgdb_mi_lifecycle_spec.spl` (`3/3 PASS`) on `STAGE2-97F762A`; `dist_build_issued_root_authority_spec.spl` Ex3 diagnosed (`O_NOFOLLOW` works on `/etc/os-release`; `seg.chars()` in `host_path_policy.spl:32` fails on `STAGE2`).
- **L3 (`499f21ecbda`, read-only audit):**
  - `todo:1401`: `node --test` SPKC P3 atomic journal suites **18/18 PASS** + `target_inventory_store_test.js` **10/10 PASS**; kept `blocked` strictly on independent Stage 3 review of `5213d49c8c30`.
  - `todo:782, 784, 785, 786`: Recorded exact `STAGE2` empirical blockers (`safe_extract_spec` 3/4 + `rt_file_write_under_root_bytes`; `resolver_graph_spec` 4/6 + `resolver.spl:226` `None`/`nil`; `durable_store_spec` + `pkg_durable_store_concurrency_it_spec` `rt_file_atomic_write`; `stream_archive_spec` `signing.spl` `hash_sha256` HIR error + `resumable_stream_spec` Ex1 PASS).
- **L4 (`7110068a0e` -> `ba11f48988d`):**
  - Fixed `LogLevel` import (`function_scope_chain_and_global_constructors_spec.spl`), `nil -> None` (`interpreter_object.spl:873`, `interpreter_types.spl:424`), and bytecode register value-copy array mutations (`interpreter_string_methods.spl`), turning `function_scope_chain_and_global_constructors_spec` (`4/4`), `js_native_confinement_spec` (`6/6`), `es2015_parser_prevention_spec` (`4/4`), and new `js_bytecode_reg_and_option_none_prevention_spec` (`2/2` + `.md` manual) green on `STAGE2-97F762A`.
  - Diagnosed `sdn_tuple_receiver_spec` (`Ok(1) == Ok(1) == false` on `STAGE2-97F762A`, fixed post-snapshot in `06c65e43d44`) and `test_daemon` unit specs (`8/8`, `6/6`, `3/3` PASS; live E2E needs `simple_test_runner`).
- **Final 97-Record State (`0` `open`):** **`41` terminal** (`30` `closed`, `10` `wontfix`, `1` `fixed`), **`31` `blocked`** (`27` non-foreign + `4` foreign), **`24` `verification_pending`**, **`1` `fix-implemented-verification-pending`**, **`0` `open`**.
