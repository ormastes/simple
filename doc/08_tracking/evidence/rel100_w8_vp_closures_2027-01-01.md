# Release 1.0.0 Wave-8 Lane A — P0/P1 `verification_pending` & `fixed` Verification and Closures (`2027-01-01`)

## 1. Execution Provenance & Honesty Declaration

- **Wave / Lane:** Wave-8 Lane A (Carbon P0/P1 VP & Fixed Closer)
- **Branch:** `work/rel100-w8-vp-close-20270101`
- **Base Commit (`release/1.0.0`):** `529f6d5b9150b2b8dda51ac9273c2dc8a4f42d69` (`Merge pull request #22836 from ormastes/work/rel100-mem-native-small-ret-leak-20261231`)
- **Host / Environment:** `linux_aarch64` (`Linux spark-f0ce 6.17.0-1032-nvidia #32-Ubuntu SMP PREEMPT_DYNAMIC aarch64 GNU/Linux`)
- **Binaries Verified:**
  - **Retained Stage-2 LLVM (`S2`):** `/home/yoon/.cache/vp-close-20261230/stage2-d867c20b/stage2/bin/simple` (`sha256: 642091746b1edb2f6d1ff13ebd54a478964b96499d0981b7b0e73edda1456563`, `86,888,168` B, built from `d867c20b2e815`, strict `file -> obj` mode)
  - **Retained Bootstrap Seed (`SEED_RETAINED`):** `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple` (`sha256: 60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`, `132,702,512` B)
  - **Current-Source Bootstrap Seed Built at `529f6d5b9150` (`SEED_TIP`):** built via `cargo build --manifest-path src/compiler_rust/Cargo.toml --profile bootstrap --bin simple` in isolated `/tmp/w8-vp-lane-a/cargo-target` (`sha256: 1e8ea87a2bfa3e6ba55312c51a0f114b32fdd7d64375425b063559d7d129780b`, `57,182,152` B; deleted after verification, `0 B` temp retained)
- **Discipline:** Zero `src/compiler` edits, zero `todo_db.sdn` edits, zero phased/sharded builds, zero fabricated off-host/hardware/published-RC receipts, `0 B` temporary artifacts retained.

---

## 2. Per-Shard Status Transitions & Executive Summary

| # | Bug Shard ID | Sev | Transition | Verdict & Rationale |
|---:|---|---|---|---|
| 1 | `seed_early_exit_array_copy_quadratic_never_freed_2026-12-30` | P1 | **`fixed -> closed`** | Verified on `linux_aarch64` at `529f6d5b9150`: Cargo `seed_early_exit_array_copy_free` `4/4` + `value_struct_copy_paths` `10/10` PASS; repro (`3/3`) and prevention (`3/3`) SSpecs PASS in both interpreter and strict Cranelift JIT (`SIMPLE_ARRAY_FREE_QUARANTINE=1`, `quarantined=438` & `69`, `0` hits). |
| 2 | `seed_struct_read_in_place_across_visible_call_2026-12-31` | P1 | **`fixed -> closed`** | Verified on `linux_aarch64` at `529f6d5b9150`: Cargo `struct_read_in_place_visible_call` `4/4` PASS; repro (`3/3`) and prevention (`6/6`) SSpecs PASS in both interpreter and strict Cranelift JIT (`SIMPLE_ARRAY_FREE_QUARANTINE=1`, `quarantined=2` & `25`, `0` hits). |
| 3 | `seed_struct_read_in_place_across_hidden_call_2026-12-31` | P1 | **`verification_pending -> closed`** | Added distinct reproducer (`3/3`) and prevention (`4/4`) SSpecs (`test/01_unit/compiler/seed/seed_struct_read_in_place_hidden_call_{repro,prevention}_spec.spl`); verified on `linux_aarch64` at `529f6d5b9150` alongside Cargo `struct_read_in_place_hidden_call` `4/4` PASS (`114` shape x hidden-stmt cases across interpreter, JIT, and native + 0-copy guardrail) in both interpreter and strict Cranelift JIT (`SIMPLE_ARRAY_FREE_QUARANTINE=1`). |
| 4 | `refused_flat_pool_breaks_next_parse_2026-12-30` | P2 | **`closed -> closed` (metadata hygiene)** | Repaired row 3 `close_evidence` so `reproducer=test/03_system/app/compiler/feature/shared_parse_cache_boundary_spec.spl` (`13/13` PASS) and `prevention=test/01_unit/compiler/frontend/refused_flat_pool_recovery_spec.spl` (`5/5` PASS) are distinct existing spec paths verified at `529f6d5b9150`. |
| 5 | `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` | P0 | **`verification_pending` (kept honestly)** | All Linux `aarch64` host gates PASS (`check-rt-thread-owner-contract.shs` `5035/5035`, `cargo test isolated_thread` `26/26`, `thread_spawn_tagged_lambda_closure_abi_spec` `4/4`, `S2` LLVM native `thread_spawn_with_args_native` `50/50` + `thread_join_value_probe` `RUN_RC=0`). Honestly held on physical board blocker `blk_bcc1_board_run` (`starfive-tigard-detect.shs` -> `tigard-not-enumerated`, `rc=2`; no `/dev/ttyUSB*` or `/dev/ttyACM*`). |
| 6 | `dbfs_fsync_ok_after_failed_write_2026-12-31` | P1 | **`verification_pending` (kept honestly)** | Seed interpreter `8/8` PASS. `$S2 run` fails on unbound extern `spl_mutex_create` (`RC=1`). Retained pre-`e333b0b5d4` `stage2-d867c20b` native probe passes (`RUN_RC=0`), bisecting the `wGH` (`e333b0b5d4ab`) `DbFsDriver._commit_inode_bytes_to_device_locked` invalid-array-handle `SIGSEGV` (`RUN_RC=139`) to `d867c20b..e333b0b5d4ab`; requires post-`529f6d5b9150` Stage-2 LLVM verification + distinct prevention spec. |
| 7 | `dbfs_non_ascii_name_makes_volume_corrupt_2026-12-31` | P1 | **`verification_pending` (kept honestly)** | Seed interpreter `4/4` PASS. `$S2 run` fails on unbound extern `spl_mutex_create` (`RC=1`). Retained pre-`e333b0b5d4` `stage2-d867c20b` native Case 1+2 probe passes (`RUN_RC=0`), bisecting the `wGH` (`e333b0b5d4ab`) Case 2 invalid-array-handle `SIGSEGV` (`RUN_RC=139`) to `d867c20b..e333b0b5d4ab`; requires post-`529f6d5b9150` Stage-2 LLVM verification + distinct prevention spec. |
| 8 | `native_build_sigsegv_function_checkpoint_with_call_values_2026-12-30` | P1 | **`verification_pending` (kept honestly)** | Local `linux_aarch64` gates all PASS (`unit_function_value_use_spec` `21/21`, `unit_function_value_use_imported_spec` `13/13`, `mir_checkpoint_call_values_native_spec` on `S2` `2/2`). Honestly held on `blk_w5f48_simpleos_rc_aarch64` / `crit_aarch64_simpleos`: `rc-1.0.0-rc.90` & `rc-1.0.0-rc.91` are `WITHDRAWN` and `tools-1.0.0-rc.92` is `PARTIAL` (`windows-x86_64` + `noarch` only; no published Linux `aarch64`/`x86_64` compiler RC yet). |

---

## 3. Exact Commands, Pass Counts, Wall Times, Peak RSS, and Artifact Hashes

| Shard Scope | Command / Probe | Engine / Mode | Pass Count / Exit | Wall Time | Peak RSS (`kB`) | Emitted Binary SHA-256 (`0 B` retained) |
|---|---|---|---:|---:|---:|---|
| Item 1 (P0) | `sh scripts/os/starfive-tigard-detect.shs` | Host hardware probe | `blocked` (`rc=2`, `tigard-not-enumerated`) | `0.02s` | — | — |
| Item 1 (P0) | `sh scripts/check/check-rt-thread-owner-contract.shs` | `clang-23` (`47` core-C objs) | `52/52` + `4983/4983` (`rc=0`) | `16.87s` | `252,920` | — |
| Item 1 (P0) | `cargo test -p simple-runtime --lib isolated_thread` | Rust `cargo test` (`529f6d5b9150`) | `26 / 26` (`rc=0`, `0.10s` exec) | `42.88s` | `2,156,100` | — |
| Item 1 (P0) | `test/01_unit/compiler/50.mir/thread_spawn_tagged_lambda_closure_abi_spec.spl` | `SEED_RETAINED --mode=interpreter` | `4 / 4` (`rc=0`) | `29.50s` | `2,313,724` | — |
| Item 1 (P0) | `S2 native-build` + 50x stress `thread_spawn_with_args_native.spl` | `S2` `native-build --backend llvm` | `BUILD_RC=0`, `50 / 50` (`rc=0`) | `42.26s` / `0.02s` | `1,785,848` / `1,492` | `6775b1b803443e2863b476663801a362dee3fa10e4e00eba79c3121375f54b54` |
| Item 1 (P0) | `S2 native-build` + run `thread_join_value_probe.spl` | `S2` `native-build --backend llvm` | `BUILD_RC=0`, `RUN_RC=0` | `19.75s` | `729,432` | `b9c4a67b7e2d81c303eb8229e76fd9c2cb30706c12cf1caf817f04c74577634c` |
| Item 2 (P1) | `test/02_integration/storage/dbfs/dbfs_failed_write_spec.spl` | `SEED_RETAINED --mode=interpreter` | `8 / 8` (`rc=0`) | `5.46s` | `363,280` | — |
| Item 2 (P1) | `test/02_integration/storage/dbfs/dbfs_non_ascii_names_spec.spl` | `SEED_RETAINED --mode=interpreter` | `4 / 4` (`rc=0`) | `2.04s` | `362,836` | — |
| Item 2 (P1) | `$S2 run dbfs_non_ascii_probe.spl` | `S2` self-hosted interpreter | `FAIL` (`rc=1`, `unbound extern: spl_mutex_create`) | `67.58s` | — | — |
| Item 2 (P1) | `S2 native-build` + `SIMPLE_MEM_HARDEN=1` `dbfs_non_ascii_probe.spl` | `S2` (`d867c20b`, pre-`e333b0b5d4`) | `BUILD_RC=0`, `RUN_RC=0` (Case 1+2) | `465.27s` / `0.01s` | `4,028,320` / `2,372` | `baefa764497fcfa8e6251f131d44fba675f4cdf82f6bf18c5c8557e8df45a772` |
| Item 2 (P1) | `S2 native-build` + `SIMPLE_MEM_HARDEN=1` `dbfs_failed_write_probe.spl` | `S2` (`d867c20b`, pre-`e333b0b5d4`) | `BUILD_RC=0`, `RUN_RC=0` (`ok=true`) | `84.78s` / `0.00s` | `1,352,092` / `1,872` | `b80ede471a45759e0a3149c0839b613508786d2a85cf61d09418f6dfb2a7d44c` |
| Item 3 (P1) | `test/01_unit/compiler/50.mir/unit_function_value_use_spec.spl` | `SEED_RETAINED --mode=interpreter` | `21 / 21` (`rc=0`) | `57.94s` | `2,043,628` | — |
| Item 3 (P1) | `test/01_unit/compiler/50.mir/unit_function_value_use_imported_spec.spl` | `SEED_RETAINED --mode=interpreter` | `13 / 13` (`rc=0`) | `67.21s` | `2,109,732` | — |
| Item 3 (P1) | `test/02_integration/compiler/backend/mir_checkpoint_call_values_native_spec.spl` | `SEED_RETAINED` + `SIMPLE_NATIVE_COMPILER=$S2` | `2 / 2` (`rc=0`, 40-fn + 12-mod native) | `11.23s` | `755,224` | — |
| Item 4 (P1) | `cargo build --profile bootstrap --bin simple` | `rustc` (`529f6d5b9150`) | `BUILD_RC=0` (`57,182,152` B) | `88.46s` | `6,101,064` | `1e8ea87a2bfa3e6ba55312c51a0f114b32fdd7d64375425b063559d7d129780b` |
| Item 4a (P1) | `cargo test -p simple-compiler --test seed_early_exit_array_copy_free` | Rust `cargo test` | `4 / 4` (`rc=0`, `0.39s` exec) | `102.71s` | `5,266,036` | — |
| Item 4a (P1) | `cargo test -p simple-compiler --test value_struct_copy_paths` | Rust `cargo test` | `10 / 10` (`rc=0`, `4.07s` exec) | `5.20s` | `315,664` | — |
| Item 4a (P1) | `seed_early_exit_array_copy_free_repro_spec.spl` | `SEED_TIP` `interpreter` / strict `cranelift-jit` (`QUARANTINE=1`) | `3 / 3` (`rc=0`) / `3 / 3` (`rc=0`, `q=438`) | `1.67s` / `0.68s` | `337,052` / `101,312` | — |
| Item 4a (P1) | `seed_early_exit_array_copy_free_prevention_spec.spl` | `SEED_TIP` `interpreter` / strict `cranelift-jit` (`QUARANTINE=1`) | `3 / 3` (`rc=0`) / `3 / 3` (`rc=0`, `q=69`) | `1.40s` / `0.61s` | `337,140` / `101,232` | — |
| Item 4b (P1) | `cargo test -p simple-compiler --test struct_read_in_place_visible_call` | Rust `cargo test` | `4 / 4` (`rc=0`, `0.14s` exec) | `1.12s` | `285,136` | — |
| Item 4b (P1) | `seed_struct_read_in_place_visible_call_repro_spec.spl` | `SEED_TIP` `interpreter` / strict `cranelift-jit` (`QUARANTINE=1`) | `3 / 3` (`rc=0`) / `3 / 3` (`rc=0`, `q=2`) | `1.37s` / `0.66s` | `337,180` / `100,872` | — |
| Item 4b (P1) | `seed_struct_read_in_place_visible_call_prevention_spec.spl` | `SEED_TIP` `interpreter` / strict `cranelift-jit` (`QUARANTINE=1`) | `6 / 6` (`rc=0`) / `6 / 6` (`rc=0`, `q=25`) | `1.43s` / `0.67s` | `336,196` / `101,372` | — |
| Item 4c (P1) | `cargo test -p simple-compiler --test struct_read_in_place_hidden_call` | Rust `cargo test` (`114` cases x 3 modes + MIR) | `4 / 4` (`rc=0`, `3.69s` exec) | `6.72s` | `315,564` | — |
| Item 4c (P1) | `seed_struct_read_in_place_hidden_call_repro_spec.spl` | `SEED_TIP` `interpreter` / strict `cranelift-jit` (`QUARANTINE=1`) | `3 / 3` (`rc=0`) / `3 / 3` (`rc=0`, `q=2`) | `1.38s` / `0.65s` | `337,012` / `100,696` | — |
| Item 4c (P1) | `seed_struct_read_in_place_hidden_call_prevention_spec.spl` | `SEED_TIP` `interpreter` / strict `cranelift-jit` (`QUARANTINE=1`) | `4 / 4` (`rc=0`) / `4 / 4` (`rc=0`, `q=3`) | `1.48s` / `0.63s` | `337,068` / `100,536` | — |
| Item 5 (P2) | `test/03_system/app/compiler/feature/shared_parse_cache_boundary_spec.spl` | `SEED_RETAINED --mode=interpreter` | `13 / 13` (`rc=0`) | `3.36s` | `431,508` | — |
| Item 5 (P2) | `test/01_unit/compiler/frontend/refused_flat_pool_recovery_spec.spl` | `SEED_RETAINED --mode=interpreter` | `5 / 5` (`rc=0`) | `37.60s` | `407,908` | — |
