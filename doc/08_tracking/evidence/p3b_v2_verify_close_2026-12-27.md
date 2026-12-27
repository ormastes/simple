# Default-Checkpoint `P3b-v8` Verification, Zero-Copy Bounded Secret Read Fix & Closure Evidence (Batch V2, 2026-12-27)

- **Lane:** `V2-P3B-DEFAULT-CKPT-VERIFY-CLOSE`
- **Host:** `linux_x86_64`
- **Target branch:** `release/1.0.0`
- **Pure-Simple Stage 3b compiler binary (`P3b-v8`):** `/home/yoon/dev/wt-rel100-bootstrap/build/p3b-seed-045eb622/simple`
  - **Version:** `Simple v1.0.0-rc.1`
  - **Artifact SHA-256:** `045eb622ef26c011bf1b1340944675d91cb91d44fd90ea1918ed8e52a2c320dc`
  - **Built from source SHA:** `29ab1c1611` (canonical `--compile-mode=file` `file -> obj`, containing PR #21451, PR #21462, PR #21463, PR #21475, PR #21476, PR #21478, PR #21494, PR #21499, PR #21531, PR #21581)
- **Official invocation invariant:** Every native verification run used **`env -u SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL`** (default checkpoint interval `16`, zero `SIGABRT` / double-free).

---

## 1. Code Fix Landed in This PR — Zero-Copy Bounded Secret File Read

- **Root Cause (`credential_password_returned_as_unwipeable_text_2026-12-24` residual):**
  - Running `sh test/01_unit/lib/crypto/native/secret_memory.shs` with default-checkpoint `P3b-v8` built both `ed25519_signs_main` (`8/8` PASS) and `credential_opens_main`, showing `password after SecretBytes.wipe(): found 0 times` and `store key: found 0 times`, while `key file hex text` dropped from `4` to **`1`** remaining occurrence.
  - Disassembly (`objdump -dr`) of the compiled `lib.nogc_sync_mut.io.file_ops._finish_bounded_no_follow_bytes` proved that passing `content: [u8]?` as a helper parameter and binding `val value = content.unwrap()` emitted an extra `rt_array_copy` of the `[u8]` key-file buffer, leaving the original buffer unwiped in heap memory after `store.spl` wiped the returned copy.
- **Fix (`src/lib/nogc_sync_mut/io/file_ops.spl`):**
  - Replaced `_finish_bounded_no_follow_bytes(content: [u8]?, label: text)` with failure-only helpers `_finish_bounded_no_follow_bytes_nil(label)` and `_finish_bounded_no_follow_bytes_err(label)` and returned `Ok(content.unwrap())` directly in `file_read_regular_no_follow_bounded_bytes` and `file_read_root_owned_no_follow_bounded_bytes`, eliminating the duplicate `[u8]` heap copy.
- **Live Verification After Fix (`P3b-v8`, `env -u SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL`):**
  - `sh test/01_unit/lib/crypto/native/secret_memory.shs` (`credential_opens_main` sha256 `0875a298656910dc136e36be51b525a3184525af0b03c7e8da25c2758495e5d8`, `ed25519_signs_main` sha256 `ca289237de616a26974d369f40bfc1f8eeccee016eee7f52a264ed0d6b442831`):
    - `ed25519_signs_main` (`plain` + `scope`): `8/8` ok (`0` secret leaks)
    - `credential_opens_main`:
      - `ok control: the sealed record held by caller: found 2 times, expected some`
      - `ok key file hex text: found 0 times, expected 0`
      - `ok password after SecretBytes.wipe(): found 0 times, expected 0`
      - `ok store key: found 0 times, expected 0`
    - Verdict: **`PASS - no secret was left; cases not measured: 0`** (`RC=0`).
  - Interpreter unit specs (`--mode=interpreter --no-db`):
    - `test/01_unit/lib/terminal/credential_secret_bytes_spec.spl`: `4/4 PASS`
    - `test/01_unit/lib/terminal/credential_secret_wipe_source_spec.spl`: `5/5 PASS`
    - `test/01_unit/lib/terminal/credential_key_file_format_spec.spl`: `15/15 PASS`
    - `test/01_unit/lib/terminal/credential_store_aead_v3_spec.spl`: `4/4 PASS`

---

## 2. Default-Checkpoint `P3b-v8` (`045eb622ef26`) Live Verification Matrix (Batch V2)

| # | Bug ID | Sev | Default-Checkpoint `P3b-v8` Result | CU-015 Distinct Passing `_spec.spl` Pair | Disposition |
|---|---|---|---|---|---|
| 1 | `native_parameter_struct_fields_all_read_at_offset_zero_2026-12-24` | **P0** | `sdn_probe.spl` (`std.common.sdn.parser.parse`) normal `BUILD_RC=0 RUN_RC=0` `6/6 OK` + `--low-memory` `BUILD_RC=0 RUN_RC=0` `6/6 OK` (`empty_list`, `one_list`, `three_list`, `inline_map`, `key_list`, `nested`) | `test/01_unit/compiler/mir/unit_symbol_number_collision_spec.spl` (`6/6`), `test/01_unit/compiler/mir/unknown_receiver_field_spec.spl` (`5/5`) | **CLOSE (`fixed`)** |
| 2 | `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` | **P0** | `thread_spawn_with_args_native.spl` `BUILD_RC=0 RUN_RC=0` (previous `mir_lower` SIGABRT `-134` on `sffi.concurrent`/`sffi.host_heap`/`concurrent.thread` eliminated) | `test/01_unit/compiler/50.mir/thread_spawn_tagged_lambda_closure_abi_spec.spl`, `test/01_unit/runtime/rt_thread_code_arg_untag_selfcheck.c` | Keep `verification_pending` (physical board `blk_bcc1_board_run` remains open) |
| 3 | `credential_store_key_list_never_wiped_2026-12-24` | **P1** | `secret_memory.shs` **`PASS - no secret was left; cases not measured: 0`** (`RC=0`, `store key: found 0 times`) | `test/01_unit/lib/terminal/credential_secret_bytes_spec.spl` (`4/4`), `test/01_unit/lib/terminal/credential_secret_wipe_source_spec.spl` (`5/5`) | **CLOSE (`fixed`)** |
| 4 | `credential_password_returned_as_unwipeable_text_2026-12-24` | **P2** | `secret_memory.shs` **`PASS - no secret was left; cases not measured: 0`** (`RC=0`, `key file hex text: 0`, `password: 0`) | `test/01_unit/lib/terminal/credential_secret_bytes_spec.spl` (`4/4`), `test/01_unit/lib/terminal/credential_secret_wipe_source_spec.spl` (`5/5`) | **CLOSE (`fixed`)** |
| 5 | `stage4_debug_cli_native_build_objectless_module_name_segv_2026-12-22` | **P1** | `src/app/dashboard/main.spl --entry-closure --backend llvm --threads 2 --emit-object` (no `--low-memory`): `BUILD_RC=0`, `84` modules rebuilt cleanly, published `dashboard.o` (0 SIGSEGV, 0 SIGABRT), alongside prior `native_reexport_only_module` (`7`) & `Future`/`Poll` (`ok`) | `test/01_unit/compiler/driver/retained_open_scope_source_texts_spec.spl` (`2/2`), `test/01_unit/compiler/driver/dep_interface_reexport_closure_spec.spl` (`3/3`) | **CLOSE (`fixed`)** |
| 6 | `ftpd_session_without_on_password_2026-12-24` | **P1** | `native-build --release --backend llvm --source src/lib --source src/app/ftpd --entry-closure --entry src/app/ftpd/main.spl`: `BUILD_RC=0`, 922 KB ELF binary | `test/01_unit/lib/nogc_async_mut/ftp_server/ftpd_login_later_spec.spl` (`16/16`), `test/01_unit/lib/nogc_async_mut/ftp_server/ftpd_login_spec.spl` (`21/21`) | **CLOSE (`fixed`)** |
| 7 | `dotq_match_arm_value_compiled_reads_true_2026-12-24` | **P1** | All 4 fixtures (`exists_bool_places.spl`, `optional_arm_joins.spl`, `exists_bool_results.spl`, `kept_exists_join_truth.spl`): `BUILD_RC=0`, `RUN_RC=0` | `test/01_unit/compiler/mir/optional_arm_join_native_spec.spl` (`21/21`), `test/01_unit/compiler/type_infer/dotq_bool_place_vs_option_into_plain_spec.spl` (`4/4`) | **CLOSE (`fixed`)** |
| 8 | `simple_memory_limit_mb_only_logged_by_self_hosted_2026-12-24` | **P2** | `SIMPLE_MEMORY_LIMIT_MB=1 simple --version` -> `RC=137` (`error: simple-runtime aborted: RSS 2MB exceeds SIMPLE_MEMORY_LIMIT_MB=1MB`); `SIMPLE_MEMORY_LIMIT_MB=4096` -> `RC=0` (`Simple v1.0.0-rc.1`) | `test/01_unit/runtime/runtime_memory_limit_spec.spl` (`1/1`, 7 live scenarios), `test/01_unit/runtime/mem_guard_owner_report_spec.spl` (`1/1`) | **CLOSE (`fixed`)** |
| 9 | `selfhosted_frontend_does_not_know_mixin_2026-12-25` | **P2** | `mixin_probe.spl` (`mixin Stamped`, `class Note with Stamped`, `struct Entry: use Stamped`) `native-build --backend llvm`: `BUILD_RC=0`, `RUN_RC=0`, stdout `alpha 3 beta 7` | `test/01_unit/compiler/10.frontend/mixin_declaration_lowering_spec.spl` (`8/8`), `test/03_system/feature/features/mixin_basic_spec.spl` (`7/7`) | **CLOSE (`fixed`)** |
