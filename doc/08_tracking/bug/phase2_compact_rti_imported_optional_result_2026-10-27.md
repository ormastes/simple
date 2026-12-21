# Phase2 compact RTI drops imported generic Result and Optional declaration owners

- **ID:** BUG-2026-10-27-PHASE2-COMPACT-RTI-IMPORTED-OPTIONAL-RESULT
- **Status:** CLOSED (2026-12-21 — Stage-4 `p4/simple native-build` of `test/fixtures/lockless_map_i64/native_contract.spl` linked 15/15 objects, SMF-packaged 18/18, and executed `LOCKLESS_MAP_NATIVE_CONTRACT_PASS` `rc=0`; see `doc/08_tracking/evidence/rel100_p4_stage4_bugclose_batch2_2026-12-21.md`).
- **Severity:** P1 for the lockless-map native acceptance path; broader compiler impact is still being scoped.
- **Owner:** phase2 compiler RTI/import owner (parent to assign).

## Reproduction

The exact diagnostic producer is `/tmp/scv-phase2-current-rebase-20261027/phase2/simple`, SHA-256 `9d202a662186f5e478381465ca357f259a84a5910285256a0945c2577fb2f73f`. Attempt 4 bound worktree commit `2eadc5c14776b92f3d278616db368e20074a9bf6`, SCV source snapshot `scv-revision-v1-f257f9c3deb2361bd9984eca75d77bdd1b52f5480d28a2ee79ddfd5e44f2cc35`, Cranelift, and `core-c-bootstrap` runtime path `/tmp/simple-sol-phase2-sanity-20261027/runtime`; the runtime source resolver was pointed at the worktree by `SIMPLE_PROJECT_ROOT`. A native build of `test/fixtures/lockless_map_i64/native_contract.spl` reached MIR, then failed on imported generic payload bindings and AsyncRef record owners:

- `TaskPollResult<Result<i64, AsyncRefError>>` payload binders reported `E-RTI-004: no local symbol`.
- MIR then reported `field 'token' is absent from exact value layout ... AsyncSubscriptionI64` and `ring_id`, `slot`, and `generation` absent from the resolved AsyncRefI64 layout.
- Imported Result/Optional matching also reported incomplete declaration ownership.

The full native build log is `/tmp/lockless-map-native-20261027/red-build4.log`. It is a compiler/MIR failure, not a behavioral test failure. The fixture did not execute and no native output was produced. Host HIR and frontend caches for attempt 4 were directed under `/tmp/lockless-map-native-20261027/isolated-cache`; shared `~/.cache/simple` was preserved on that attempt.

The adjacent RTI investigation is `/tmp/simple-fix-retained-enum-owner-20261027/doc/08_tracking/bug/compact_declaration_rti_rows_missing_imported_optional_record_2026_10_27.md`, with evidence under `/tmp/retained-enum-owner-20261027` and additional old-producer reds under `/tmp/retained-enum-owner-tdd-red-20261027`. That report identifies a likely missing compact provider callable-signature row path. This lockless-map report records the specific imported generic `TaskPollResult` and AsyncRef record symptom; it does not claim the adjacent authored repair fixes this failure.

## Temporary workaround and recovery

`test/fixtures/lockless_map_i64/core_native_contract.spl` exercises only the real scalar arena core, without imported generic enum or AsyncRef record values. Its marker is immediately above the affected test body. It does not replace, disable, or weaken the full typed fixture or SSpec integration test. The complete typed path remains BLOCKED and unqualified.

The separate core-only diagnostic did compile/link and execute. With an intentional TDD sabotage in `core_try_start_i64` (always returning false), `/tmp/lockless-map-native-20261027/core5/fixture` printed `LOCKLESS_CORE_NATIVE_FAIL:8` and exited 8, matching the fixture's failed first-start assertion. Its binary SHA-256 is `fcf55e988ec42dc5b5a5b628022d007b44e77f29afc9039f52967a318b145f0a`; source fixture SHA-256 is `04c17fd2bba83a4cf33eea809e0f0169663585d89213656ff681312621087ce3`; runtime source `src/runtime/runtime_native.c` SHA-256 is `6c6d1d4c26f9028988ceb2ca247031e3a09cc912bdbe5c5709b196cf6fe49202`. Attempt used the exact phase2 diagnostic compiler above, its core-C bootstrap runtime resolver pointed at this worktree (`rt_dir=/home/yoon/dev/simple-lockless-map-20261027/src/runtime`), and the private core5 cache. This is a genuine RED for the scalar start claim only. It is not GREEN and says nothing about AsyncRef/SimpleRing.

Recovery requires a rebuilt phase2 producer that compiles the original `TaskPollResult.Pending(token)` and `Ready(result)` patterns and preserves the AsyncRefI64/AsyncSubscriptionI64 exact record layouts across module boundaries. Then run the full original native fixture plus the typed AsyncRef/SimpleRing SSpec against that producer, retain raw logs and output hashes, and only afterward remove the scalar-fixture workaround marker in a separate reviewed change.

**Bug DB:** no matching canonical record was found in this checkout's `doc/08_tracking/bug/bug_db.sdn`. Database registration is pending; this report and marker do not claim database coverage.

## WA-W2-3 Fixtures Audit (2026-11-26)
- **Classification:** `KEPT-WITH-REASON` for `test/fixtures/lockless_map_i64/accessor_native_diagnostic.spl` and `test/fixtures/lockless_map_i64/core_native_contract.spl`.
- In-tree HIR lowering (`src/compiler/20.hir/hir_lowering/statements.spl` + `expression_core.spl`) now resolves unannotated `val r = match ...` -> `val sub = match r.subscribe(tok):` -> `match sub.poll(): case TaskPollResult.Ready(outcome):` cleanly (`hir=0 mir=0 llvm=0 void=0`, verified in `wa_w2_lane3_fixtures_audit_spec.spl` and `erased_generic_class_optional_field_roundtrip_spec.spl`).
- **Why kept (`KEPT-WITH-REASON`):** Native acceptance of `test/fixtures/lockless_map_i64/native_contract.spl` under Phase-2 compact RTI / pinned Stage-2 seed (`9d202a662186`) has not yet been re-qualified with a rebuilt Phase-2/Stage-2 producer, so both reduced diagnostics stay intact and `wa_w2_lane3_fixtures_audit_spec.spl` lines 122-123 & 156-159 keep enforcing their markers.
- **Grammar fix:** Moved `# @workaround bug=BUG-2026-10-27-PHASE2-COMPACT-RTI-IMPORTED-OPTIONAL-RESULT ...` in `accessor_native_diagnostic.spl` from line 1 (above comments) to immediately precede `val pending_poll = subscription.poll()` so `parse_workaround_source` succeeds. Both fixtures stay intact and pass in `--mode=interpreter`.


## Fix & MIR Verification (2026-12-07, session `goal-a2-a1-4`)
- **Reproduced on Stage-3 LLVM binary (`bin/simple`):** `test/fixtures/lockless_map_i64/native_contract.spl` compiled/linked cleanly (no `E-RTI-004`) and passed interpreted, but Stage-3 native execution failed with `LOCKLESS_MAP_NATIVE_CONTRACT_FAIL:43` (`if completion.task_key != 1004u64`). Disassembly showed `completion.task_key` loading `[x8]` (offset 0, `token`) instead of offset 8 (`task_key`).
- **Root cause:** `decode_deep_binding_slot_v1` in `src/compiler/50.mir/_MirLoweringExpr/enum_constructor_payload.spl:931-938` gated `HirTypeKind.Named(record_sym, record_args)` on `record_args.len() == 0`, skipping instantiated generic structs like `RingCompletion<i64>` (`record_args.len() == 1`) when lowering `case Ok(Some(completion)):`.
- **Fix:** Removed `record_args.len() == 0` guard in `decode_deep_binding_slot_v1` and passed `Named(record_sym, record_args)` into `decode_declared_enum_payload_slot` so `struct_value_syms` and `local_hir_types` are recorded for generic structs.
- **Verified (interpreter MIR & unit specs):**
  - `test/01_unit/compiler/mir/nested_optional_generic_struct_match_mir_spec.spl`: `2 total, 2 passed, 0 failed` (`GetField` field `1` for `completion.task_key`, field `3` for `completion.value`, zero `E-RTI-004`/fatal errors).
  - `test/01_unit/lib/nogc_async_mut/async_ring/simple_ring_rti004_wa_spec.spl`: `6 total, 6 passed, 0 failed`.
  - `test/01_unit/lib/nogc_async_mut/lockless_map_boundary_contract_spec.spl`: `5 total, 5 passed, 0 failed`.
- **Remaining check:** Rebuild Stage-3/Stage-4 `bin/simple` and re-run `native-build --backend llvm` on `test/fixtures/lockless_map_i64/native_contract.spl` (`LOCKLESS_MAP_NATIVE_CONTRACT_PASS`).
