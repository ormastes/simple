# Wave 6A-3: Genuine Managed stage=stage2 Self-Hosted Interpreter / Frontend / Driver / SHB / P3 Closure Sweep (2026-12-30)

## Environment and Compiler Identity

- **Host:** `linux-x86_64` (Ubuntu Linux, 61 GiB RAM)
- **Worktree Base:** `origin/release/1.0.0` (`a095cee527da7ca8bb106fa3029c1fb9ac0b2235`)
- **Admitted Stage-2 Compiler (`S2`, `stage=stage2`):** `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/simple`
  - **Source SHA:** `22f83b6c195eea7b55869a98cc67b3d157056a66`
  - **Binary SHA256:** `a302cade03a41b4d38de11bb560657b0dcc32c20218b193dad566afdb5c65528`
  - **Provenance Receipt:** `stage2-provenance: pure-simple` (`sha256=087179d9459bee6e4b8270b5bd61c0a996d616903bae6d9c99d65af67c0d4821`)
  - **Sanity Receipt:** `stage2-sanity: pass` (`sha256=e24c4693dcb0f851d99629c8fc354a9d041ea77c6ad5e9feb37d041e0ee28805`)
  - **Ancestry Verified in `22f83b6c19`:** `163793600e`, `950816924b`, `3a38a0d64e`, `620cb0a421`, `3303c1c023`, `8e11cb8cf8b`, `3a2c1ef091a`, `96a9f450df2`, `2ebc6176ce` (all `git merge-base --is-ancestor` RC=0).
- **Seed Binary (for `close bug --dry-run` and outer spec harness):** `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-seed-bin/simple` (`sha256=bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`)
- **Execution Guards:** Sequential execution under `systemd-run --user --scope -p MemoryMax=6G` or `8G`, `SIMPLE_LIB=src`, `SIMPLE_FILE_WORKERS=1`, and `MALLOC_PERTURB_=170` on native executables.

## Summary Table (14 Target Shards: 4 CLOSED, 10 HELD `verification_pending`)

| # | Sev | Bug ID | Verdict | Summary of Measured Evidence on `stage=stage2` (`22f83b6c19`) |
|---|---|---|---|---|
| 1 | P2 | `interp_range_bound_accessor_stops_2026-12-24` | **CLOSED** | `S2 run` passed all 3 exact blocker probes: `0..xs.pop()` + `xs.first()..:` printed `012|123` (RC=0, 17s); `es.first()..:` stopped with `first on empty array` (RC=1, 2s); `0..ns.pop()` on `[Some(1), None]` stopped with `pop: element is None` (RC=1, 1s). Seed repro 7/7 and prevention 4/4 already verified. |
| 2 | P2 | `interp_optional_payload_of_result_keeps_option_2026-12-25` | **CLOSED** | `S2 run` passed exact doc repro (`f(None)` stops with `unwrap called on None`, RC=1, 2s), present/enum/`Result<i64?,text>` (`int=42 enum=blue opt_is_ok=true opt_is_none=true`, RC=0, 2s), full Decision 34 matrix (`a=7..dv=16`, RC=0, 1s), and 3 absent probes (`Err(None)`, `Ok(Ok(None))`, `G(r: Ok(None))` all stop with `unwrap called on None`, RC=1, 2s each). Seed repro `interpreter_optional_result_payload_spec.spl` 4/4 PASS (RC=0) and prevention `interpreter_option_plain_place_prevention_spec.spl` 7/7 PASS (RC=0). |
| 3 | P2 | `interp_omitted_optional_field_missing_2026-12-26` | **CLOSED** | `S2 run` omitted optional struct/class probe printed `s=2 x=40 c=ok y=none tag=7` (RC=0, 2s); omitted required non-optional field control rejected with `E_ATTR_REQUIRED_UNINIT` (RC=1, 2s). Seed repro 6/6 and prevention 6/6 already verified. |
| 4 | P2 | `parser_nested_block_do_import_typed_var_gaps_2026_11_07` | HELD `verification_pending` | All 5 live `S2` parser probes PASS (`do=42 nested=42` on `S2 run` RC=0 2s and `S2 native-build --backend llvm` RC=0 9s + native exec RC=0; `var new: [i64]` refused RC=1 1s; `use provider.{items as new}` refused RC=1 2s; `use provider.{new}` refused RC=1 2s). Held on `blk_selfhost_do_bridge`: full `S2 run` of `import_alias_new_refused_spec.spl` (example 1 ok, RC=143 earlyoom at 330s) and `dynamic_array_without_value_message_spec.spl` (example 1 ok, RC=143 at 254s) exceeded 8G memory under double interpretation, and `S2 native-build` timed out at 480s/600s. |
| 5 | P2 | `hir_rejects_return_unit_in_untyped_main_2026-09-01` | HELD `verification_pending` | `S2 run examples/09_embedded/simpleos_nvme_fw/fw/admin_transport_check.spl` lowered all 165 modules with 0 `untyped function returns a value` errors and passed 38/38 assertions up to `overlapping regions are not disjoint (0)`, then hit OOM `RC=137` at both `MemoryMax=6G` (183s) and `MemoryMax=8G` (243s) inside `admin_open()` (`while k < 16400: mem.push(0)`). `S2 native-build` timed out at 720s (RC=124). Seed specs `return_unit_in_untyped_main_spec.spl` 3/3 PASS and `bare_return_in_valued_fn_spec.spl` 10/10 PASS. Held on `blk_p3p4_compiler_with_fix` (`ADMIN TRANSPORT OK` not reached under `S2 run` within 8G). |
| 6 | P2 | `native_sspec_four_failures_exit_zero_2026-09-29` | **CLOSED** | Exact blocker command with `SIMPLE_NATIVE_COMPILER=$S2` (`SIMPLE_FILE_WORKERS=1`, `MemoryMax=8G`) passed `test/03_system/compiler/native_spec_exit_code_spec.spl` 2/2 PASS (0 failed, 0 skipped, RC=0, 826s). Direct `S2 native-build --backend llvm` of `one_failure.spl` (RC=0, 313s) produced native binary exiting RC=1 with `FAILED`. Seed `runtime_bdd_exit_status_spec.spl` 1/1 PASS (RC=0, 2s). |
| 7 | P2 | `core_interpreter_star_import_misses_reexported_names_2026-12-26` | HELD `verification_pending` | Ancestry of `620cb0a421` confirmed in `22f83b6c19`; 261-module compiled Stage-2 probe deferred per wave budget and stop-to-commit directive. Blocker `blk_stage3a_rebuild_with_fix` remains active. |
| 8 | P2 | `shb_cache_process_file_never_parses_the_source_2026-12-25` | HELD `verification_pending` | 256-module compiled Stage-2 SHB probe deferred per wave budget and stop-to-commit directive; compiled Stage-2 SHB proof remains pending. |
| 9 | P2 | `shb_extractor_puts_type_numbers_into_text_fields_2026-12-25` | HELD `verification_pending` | Shared 256-module compiled Stage-2 SHB probe deferred per wave budget and stop-to-commit directive; compiled Stage-2 SHB proof remains pending. |
| 10 | P2 | `mir_text_bytes_unresolved_inferred_trim_receiver_2026-10-23` | HELD `verification_pending` | Workaround confirmed retired at `src/lib/common/sdn/parser.spl:33` (`val trimmed = _sdn_strip_leading_comment_lines(source).trim()`). Seed `text_bytes_inferred_trim_receiver_spec.spl` 3/3 PASS and `wa_lib_mir_remaining_retirement_spec.spl` 5/5 PASS. `S2 native-build` of `text_bytes_inferred_trim_receiver_spec.spl` timed out at 480s (RC=124); `test_runner_new/main.spl` probe cancelled immediately upon internal `--hir-shard=0/1` spawn. Blocker `blk_c21fb_textbytes` remains active. |
| 11 | P3 | `closure_parity_check_exempts_authored_imports_2026-12-23` | HELD `verification_pending` | Ancestry of `3303c1c023` confirmed in `22f83b6c19`. Seed `closure_parity_unexempt_spec.spl` 2/2 PASS and `closure_parity_same_dir_unexempt_prevention_spec.spl` 2/2 PASS. `SIMPLE_CLOSURE_PARITY_CHECK=1 S2 native-build` passed on small entry (RC=0, 7s) and cleared Phase 1 on `src/app/cli/main.spl` with 0 `CLOSURE_PARITY_MISMATCH` errors before 180s timeout (RC=124, seq=1778), but default preclosed route does not trigger worker re-walk parity check. Blocker `blk_closure_parity_stage2_rebuild` remains active. |
| 12 | P3 | `legacy_interpreter_index_error_texts_2026-12-23` | HELD `verification_pending` | Ancestry of `8e11cb8cf8b` confirmed in `22f83b6c19`. `S2 run test/01_unit/compiler/frontend/legacy_interp_index_error_spec.spl` completed HIR lowering of all 279 modules (~367-382s) and printed header `legacy core interpreter index errors and negative indices`, then exited `RC=143` (earlyoom SIGTERM at 8G memory + 6.2G swap peak) at 445s (`MemoryMax=6G`) and 434s (`MemoryMax=8G`). Blocker `blk_r2b_stage2` remains active. |
| 13 | P3 | `interp_statement_order_without_surfaces_silent_2026-12-23` | HELD `verification_pending` | Ancestry of `3a2c1ef091a` confirmed in `22f83b6c19`; 544-module `S2 run imported_module_statements_run_spec.spl` deferred per wave budget and stop-to-commit directive. Blocker `blk_r2b_stage2` remains active. |
| 14 | P3 | `scv_receipt_bridge_module_surface_name_path_mismatch_2026_12_12` | HELD `verification_pending` | Ancestry of `96a9f450df2` confirmed in `22f83b6c19`; 1048-module `S2` bridge build/run deferred per wave budget and stop-to-commit directive. Blocker `blk_c21fb_bridge` remains active. |

## Detailed Verification Records for Closed Shards (4)

### 1. `interp_range_bound_accessor_stops_2026-12-24` (CLOSED)

- **Stage-2 Run Probes (`S2`, `stage=stage2`, `linux-x86_64`):**
  - `0..xs.pop()` + `xs.first()..:` (`xs = [1, 2, 3]`): stdout `012|123`, `RC=0` (17s).
  - `for i in es.first()..:` (`es: [i64] = []`): stderr `Interpret error ... first on empty array`, `RC=1` (2s).
  - `for i in 0..ns.pop():` (`ns: [i64?] = [Some(1), None]`): stderr `Interpret error ... pop: element is None`, `RC=1` (1s).
- **Distinct Specs:** `test/01_unit/compiler/backend/interpreter_range_bound_accessor_spec.spl` (7/7 PASS) and `test/01_unit/compiler/backend/interpreter_range_bound_accessor_prevention_spec.spl` (4/4 PASS).

### 2. `interp_optional_payload_of_result_keeps_option_2026-12-25` (CLOSED)

- **Stage-2 Run Probes (`S2`, `stage=stage2`, `linux-x86_64`):**
  - Exact doc repro `fn f(p: i64?) -> Result<i64, text>: Ok(p); print "{f(None).is_ok()}"`: stderr `Interpret error ... unwrap called on None`, `RC=1` (2s).
  - Present scalar, enum, and `Result<i64?, text>`: stdout `int=42 enum=blue opt_is_ok=true opt_is_none=true`, `RC=0` (2s).
  - Full Decision 34 present matrix (`Ok`, `Result.Ok`, `Err`, `Result.Err`, `f64`, `bool`, `text`, struct, class, enum, `Result<i64?, text>`, `Result<(), text>`, nested `Ok(Ok(p))`, `Some(Ok(p))`, param/struct/list/dict slots): stdout `a=7 b=8 c=9 d=10 e=2.5 f=true g=hi h=11 i=12 j=13 k=true,true u=true n=14 s=15 t=16 gs=16 lv=16 dv=16`, `RC=0` (1s).
  - Absent payload probes (`Err(None)`, `Ok(Ok(None))`, `G(r: Ok(None))`): all 3 stopped with `Interpret error ... unwrap called on None`, `RC=1` (2s each).
- **Distinct Specs (Seed Replay):**
  - `test/01_unit/compiler/backend/interpreter_optional_result_payload_spec.spl`: `outcome=OK declared>=4 executed=4 passed=4 failed=0` (`RC=0`, 147s).
  - `test/01_unit/compiler/backend/interpreter_option_plain_place_prevention_spec.spl`: `outcome=OK declared>=7 executed=7 passed=7 failed=0` (`RC=0`, 71s).

### 3. `interp_omitted_optional_field_missing_2026-12-26` (CLOSED)

- **Stage-2 Run Probes (`S2`, `stage=stage2`, `linux-x86_64`):**
  - Omitted optional struct/class fields (`S(b: 2).v ?? 40`, `C(name: "ok").note ?? "none"`, explicit default `tag: i64 = 7`): stdout `s=2 x=40 c=ok y=none tag=7`, `RC=0` (2s).
  - Omitted required non-optional field (`Req(a: 1)`): stderr `E_ATTR_REQUIRED_UNINIT: required field 'Req.b' is not initialized at this construction; it declares no default`, `RC=1` (2s).
- **Distinct Specs:** `test/01_unit/compiler/backend/interpreter_omitted_optional_field_spec.spl` (6/6 PASS) and `test/01_unit/compiler/backend/interpreter_omitted_optional_field_prevention_spec.spl` (6/6 PASS).

### 4. `native_sspec_four_failures_exit_zero_2026-09-29` (CLOSED)

- **Stage-2 Native Replay (`SIMPLE_NATIVE_COMPILER=$S2`, `stage=stage2`, `backend=llvm`, `linux-x86_64`):**
  - `test/03_system/compiler/native_spec_exit_code_spec.spl`: `SPEC FILE VERDICT: test/03_system/compiler/native_spec_exit_code_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`, 826s).
  - Direct `S2 native-build --backend llvm --source src/lib --entry-closure --entry test/fixtures/compiler/native_spec_exit/one_failure.spl` (`RC=0`, 313s): native executable printed `it passes ... ok` / `it fails on purpose ... FAILED` and exited `RC=1` under `MALLOC_PERTURB_=170`.
- **Distinct Specs:** `test/03_system/compiler/native_spec_exit_code_spec.spl` (2/2 PASS) and `test/01_unit/runtime/runtime_bdd_exit_status_spec.spl` (1/1 PASS, `RC=0`, 2s).
