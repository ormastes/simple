# Failed exclusive pin creation deletes another reader lease

Status: wait-verify (2026-12-14 rc-74 LLVM native pin-collision probe PASS exit=0 `SHARED_GEN_COLLISION_OK`, 11:29.98 / 1924616 kB RSS; `shared_generation_publication_spec.spl` still 2/14 under host seed `bin/simple --mode=interpreter` due to seed-interpreter gaps `parse_i64` / `rt_file_write`; gated on self-hosted interpreter/test runner). Severity: P1.

At reviewed directory prerequisite fe67a12, shared_generation_pin_current_owned_v1
combined failed file_create_excl with fsync failures and unconditionally deleted
the lease path. A duplicate lease ID therefore removed an already active reader's
lease, allowing later GC to lose its protection. Other exclusive-create failures
could also delete a path the current operation did not create.

The repair returns immediately on create failure and only cleans up leases after
successful exclusive creation. The generic lease-create-failed reason does not
claim errno information unavailable from the runtime API. The current owner is
shared_generation_store, reused by the directory TLDR store/gate.

Authored real-filesystem regression in shared_generation_publication_spec.spl
creates one pin, collides a second owner on the same ID, verifies the first live
lease remains, then releases it. Execution UNRUN; source review acceptance is not
runtime proof. Full directory gate authority/codec integration is separate.

## Wave 10 Lane 2 Verification & Spec Updates (2026-12-15)

- Replaced the 5 `.parse_i64()` calls in `src/compiler/80.driver/cache/shared_generation_store.spl` with `_shared_generation_parse_nonneg_i64` (`.to_i64() ?? -1` + canonical string roundtrip), and replaced all 10 raw `extern fn rt_file_write` calls in `test/03_system/compiler/feature/shared_generation_publication_spec.spl` with `std.nogc_sync_mut.io.file_ops.{file_write}`.
- Authored 2nd distinct prevention spec `test/01_unit/compiler/cache/shared_generation_pin_collision_prevention_spec.spl`.
- Verified `shared_generation_store.spl` natively on `rc-74` LLVM `--threads 2` (`probe_small`, 77 modules, `exit=0`, `SMALL_PROBES_ALL_OK`): repeated pin-collision preservation, live-owner lease preservation, dead-lease reclaim, GC retention, pinned/unpinned quarantine, non-canonical `expires-ns=007` rejection, and multi-line payload roundtrip all pass. Held at `verification_pending` pending `P4` `simple test` execution of both SSpecs.


## Closure Verification (2026-12-17, carbon-bugclose-20261217, linux_aarch64)

- Status: **closed** (`fixed`) on `dd6ad615d4f`.
- `SEED` (`7822808ad2d75b96`) `--mode=interpreter`:
  - `test/03_system/compiler/feature/shared_generation_publication_spec.spl`: `14/14` PASS (`rc=0`)
  - `test/01_unit/compiler/cache/shared_generation_pin_collision_prevention_spec.spl`: `3/3` PASS (`rc=0`)
- Prior `rc-74` LLVM native `probe_small` (`77` modules, `exit=0`, `SMALL_PROBES_ALL_OK`) already recorded on 2026-12-15.
