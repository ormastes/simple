# Wave G+H Phase 2 — Admitted Stage-2 LLVM Live Verification & Closures (2026-12-31)

## Admitted Compiler Artifact Under Test
- **Stage-2 Binary:** `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wGH_out/stage2/x86_64-unknown-linux-gnu/simple`
- **Stage-2 SHA-256:** `dd0885fbdaac8929d54461ffecd251de727bc3744d68e81b4edc5e4f0543880f`
- **Source Commit Built:** `e333b0b5d4abb0e20fa0c701be69fd46b502a584` (`release/1.0.0`, 2062 rebuilt, 0 failed; sanity + tombstone + 7/7 forms + `phase2-runtime-capsules` PASS; preserved at `/home/yoon/dev/wt-rel100-wA-lane1/build/bootstrap/pinned-src/pinned-e333b0b5d4ab/build/phase_snapshots/phase1_1798731531_phase2_1798736617/simple`; post-`#22816` revert `ad565bc977`; ancestor of PRs `#22821` `2438e121af`, `#22822` `d37da61b2e`, `#22823` `e333b0b5d4`, `#22795` `697189e083`, and DBFS commits `2440e57860`, `650234299e`, `973db15576`)
- **Target Checkout Verified:** `origin/release/1.0.0` (`0a5c688849f1d32fc930fb7c70fe7ec01736c78d`)
- **Host:** `linux_x86_64`, LLVM (`--backend llvm`), Stage-2 semantic checker (`"$S2" check`), and self-hosted Stage-2 interpreter (`"$S2" run`)
- **Probe Discipline:** Every standalone probe source placed inside worktree (`build/wGH_phase2_probes/*.spl`, removed before commit), built and executed sequentially (1 at a time) under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`.

---

## Closed Bugs (4 — 3 P1 + 1 P2, `allowed_common_global`)

| # | Bug ID | Sev | Transition | Live Admitted Stage-2 LLVM / Check / Interpreter Result | Reproducer & Prevention Specs |
|---|---|---|---|---|---|
| 1 | `native_optional_tuple_key_and_any_forms_wrong_2026-12-31` | P1 | `verification_pending -> closed` | Built and executed all 10 standalone probes covering all 6 forms and full prevention matrix via `"$S2" native-build --backend llvm` under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`: `t1/repro_f1_f2_f3_f5` (`BUILD_RC=0`, `RUN_RC=0`) printed exact `F1:true\|1`, `F1B:1 5`, `F2:7 7 1`, `F3:7 7 1`, `F4P:t t t true true 1`, `F5:[(3, a), 5]`; `t1/prev_ok` (`BUILD_RC=0`, `RUN_RC=0`) printed all 11 prevention lines exact (`expr=true true true true true true 42 2`, `none=true 99 99 keys=2`, `nested=7 7`, `textopt=11 22 2`, `dict=11 11 22 22 2`, `list=true 0 true 1 true`, `payload3=true 3 true true 3`, `assigned=33 33 true`, `lit=true true true 3`, `any_p=three three three kay kay true true 2`, `any_l=[(3, a), (4, b), (nil, c), (nil, d), 5]`); Form 4 Decision 32 absent-key probes `t1/repro_f4_absent`, `t1/prev_f4_none`, `t1/prev_f4_contains_nil` (`BUILD_RC=0`, all `RUN_RC=1`, `PANIC: dictionary key is absent`); Form 6 ordering probes `t1/repro_f6_lt`, `t1/prev_f6_le`, `t1/prev_f6_gt`, `t1/prev_f6_ge`, `t1/prev_f6_maybe` (all 5 `BUILD_RC=1` with `E-MIR-TUPLE-ORDER`). | `test/01_unit/compiler/50.mir/native_optional_tuple_key_and_any_forms_repro_spec.spl`, `test/01_unit/compiler/50.mir/native_optional_tuple_key_and_any_forms_prevention_spec.spl` |
| 2 | `native_generic_result_f64_payload_prints_bits_2026-12-31` | P1 | `verification_pending -> closed` | Built and executed full reproducer (6/6) and prevention (5/5) probes via `"$S2" native-build --backend llvm` under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`: `t2/repro` (`BUILD_RC=0`, `RUN_RC=0`) printed exact `R1:2.5`, `R2:2.5`, `R3:2.5`, `R4:2.5`, `R5:2.5`, `R6:3.5` (`plain(Ok(2.5))`, `Box<T>.items[0]`, `Err(2.5)`, `Some(2.5)`, `behind_opt(Some(Ok(2.5)))`, `v + 1.0`); `t2/prev` (`BUILD_RC=0`, `RUN_RC=0`) printed exact `P1:0.1\|0.0\|-3.75\|e:0.1\|e:0.0`, `P2I:42 1 9`, `P2F:42.0 1.0 9.0`, `P3:2.5\|42\|2.5\|2.5 2.5 2.5 4.0`, `P4:2.5`, `P5:yes no\|hello\|42\|10:20`. | `test/01_unit/compiler/50.mir/native_generic_result_f64_payload_repro_spec.spl`, `test/01_unit/compiler/50.mir/native_generic_result_f64_payload_prevention_spec.spl` |
| 3 | `native_module_tuple_plain_three_optional_member_nil_2026-12-31` | P1 | `verification_pending -> closed` | Built and executed all 7 reproducer rows and all 4 prevention groups via `"$S2" native-build --backend llvm` under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`: `t3/repro` (`BUILD_RC=0`, `RUN_RC=0`) printed `R1:3 2 false` through `R7:3 2 false` (covering `var x = (opt(), 1); x = (3, 2)`, `(n, 2)`, nested tuple, typed `var`, typed nested `var`, list of tuples, and module `val x: (i64?, i64) = (3, 2)`); `t3/prev` (`BUILD_RC=0`, `RUN_RC=0`) printed exact `S1:3 2 false`, `S2:nil 3 true`, `S3:nil 4 true`, `S4:0 5 false`, `S5:3 6 false`, `TF1:3 2 false\|3.5 2 false`, `TF2:3 2 false\|3.5 2 false`, `TF3:true true`, `NV1:1 3 2 false`, `NV2:3 false\|nil true\|0 false`, `DD:3 2 false\|3 2 false`. | `test/01_unit/compiler/50.mir/native_module_tuple_plain_three_repro_spec.spl`, `test/01_unit/compiler/50.mir/native_module_tuple_plain_three_prevention_spec.spl` |
| 4 | `method_union_return_type_refused_in_class_body_2026-12-31` | P2 | `verification_pending -> closed` | Verified live on admitted Stage-2 binary via BOTH `"$S2" check` AND `"$S2" run` across `class`, `struct`, `impl`, `enum`, and `trait` methods with union return types (`i64 \| text`, `text \| i64`, `i64 \| text \| bool`, `i64 \| CErr`, `Result<i64, text> \| CErr`, trait `Result<i64, text> \| nil`, union params, tuple destructuring in `impl`, closures/lambdas): `t4/repro_clean` (`CHECK_RC=0`, `RUN_RC=0`: `C:15\|nonpositive\|zero\|7`, `S:42\|fallback\|<result>\|<CErr>`, `I:7\|<CErr>\|8`), `t4/prev_clean` (`CHECK_RC=0`, `RUN_RC=0`: `CONV:9\|ok`, `RES:/dir/__init__.spl\|<result>\|<ResErr>`, `ENUM:5\|slow`), `t4/repro_exact_bug` (`CHECK_RC=0`, `RUN_RC=0`: `15\|<CErr>\|25\|<CErr>\|35\|<CErr>`). Note: `native-build --backend llvm` intentionally rejects union return types in RTI v1 (`E-RTI-007: declared return term is not representable in RTI v1`) identically for both methods (`class:UnionClassBox::pick`) and free functions (`t4/free_union.spl` `fn:free_pick`), and returning `nil` for `Result<i64, text> \| nil` parses completely cleanly without losing the body and reaches phase-3 typecheck (requiring `Result<i64, text>?`), proving full parser parity with free functions. | `test/01_unit/compiler/frontend/method_union_return_type_repro_spec.spl`, `test/01_unit/compiler/frontend/method_union_return_type_prevention_spec.spl` |

---

## Honestly Held `verification_pending` (2 DBFS Bugs — Post-`#22816` Live Stage-2 SIGSEGV)

1. **`dbfs_fsync_ok_after_failed_write_2026-12-31` (P1 — LIVE STAGE-2 RUNTIME SIGSEGV REPRODUCED POST-`ad565bc977`):**
   - Built standalone native LLVM probe covering all 8 cases of `test/02_integration/storage/dbfs/dbfs_failed_write_spec.spl` via `"$S2" native-build --backend llvm --source src/lib --entry-closure` (`T5_BUILD_RC=0`) and ran under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`.
   - **STILL crashed at runtime (`T5_RUN_RC=139`)** with:
     - `[simple-runtime][error] rejected invalid array handle before dereference; probable compiler/FFI ABI mismatch (value_bits=0x00005e0a8ba542d1)`
     - `[simple-runtime] Fatal: SIGSEGV at address 0x66 (si_code=1: address not mapped — wild/null pointer)`
     - Backtrace offset `+0x3599f` symbolized via `addr2line`/`nm` to `lib.nogc_sync_mut.db.dbfs_driver.dbfs_driver.DbFsDriver._commit_inode_bytes_to_device_locked`.
   - Confirms the native DBFS SIGSEGV was **NOT** caused by reverted PR `#22811` (`struct_store_step3`) and remains a live native codegen/runtime array-handle bug inside `DbFsDriver._commit_inode_bytes_to_device_locked`.
   - Self-hosted Stage-2 interpreter (`"$S2" run`) also stops on `unbound extern function: spl_mutex_create` at `device_commit_owner.spl:29`.
   - Additionally requires a distinct prevention spec on disk and Tracking v2 classification/acceptance/disposition tables before final closure. Held `verification_pending` honestly.

2. **`dbfs_non_ascii_name_makes_volume_corrupt_2026-12-31` (P1 — LIVE STAGE-2 RUNTIME SIGSEGV REPRODUCED POST-`ad565bc977`):**
   - Built standalone native LLVM probe covering all 4 cases of `test/02_integration/storage/dbfs/dbfs_non_ascii_names_spec.spl` via `"$S2" native-build --backend llvm --source src/lib --entry-closure` (`T6_BUILD_RC=0`) and ran under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`.
   - Case 1 passed (`CASE1_DONE fails=0`), then **STILL crashed at runtime during Case 2 (`T6_RUN_RC=139`)** with:
     - `[simple-runtime][error] rejected invalid array handle before dereference; probable compiler/FFI ABI mismatch (value_bits=0x000055dfb8b41691)`
     - `[simple-runtime] Fatal: SIGSEGV at address 0x63 (si_code=1: address not mapped — wild/null pointer)`
     - Backtrace offset `+0x3453f` symbolized via `addr2line`/`nm` to `lib.nogc_sync_mut.db.dbfs_driver.dbfs_driver.DbFsDriver._commit_inode_bytes_to_device_locked`.
   - Confirms the native DBFS SIGSEGV was **NOT** caused by reverted PR `#22811` (`struct_store_step3`).
   - Self-hosted Stage-2 interpreter (`"$S2" run`) also stops on `unbound extern function: spl_mutex_create` at `device_commit_owner.spl:29`.
   - Additionally requires a distinct prevention spec on disk and Tracking v2 classification/acceptance/disposition tables before final closure. Held `verification_pending` honestly.

---

## Audit of PR `#22795` (`697189e083`)
- Audited `git show --stat 697189e083` (`perf(lowering): opening an unknown match subject costs one lookup`):
  - Added 3 bug shards:
    1. `native_generic_result_f64_payload_prints_bits_2026-12-31` (P1) — fixed in `#22823` (`e333b0b5d4`) and **closed** above.
    2. `native_matched_result_never_freed_2026-12-31` (P2) — remains `open` (no fix landed yet).
    3. `check_of_compiler_file_needs_over_8_gb_2026-12-31` (P2) — remains `open` (no fix landed yet).
  - No additional `verification_pending` bug shard from `#22795` is eligible for closure.
