# Seccomp existing-threads test hangs in parallel runs

Status: closed (P3), fixed in `db605a07ef7cfac494ee627271642f8656f4ea06`. Test code only.

`linux_seccomp_filter_applies_to_existing_threads` forked the multithreaded test
binary and then started a thread in the child. Occasionally the child never
finished: the parent sat in `waitpid` and both child threads on a futex (seen in
review, 2 of 300 runs). The probable cause is a lock that another test's thread
held at the moment of the fork. The exact lock was not identified.

The six irreversible sandbox tests no longer fork. Five re-execute the test
binary for the one test (`own_process_test.rs`); the Landlock test uses a thread,
because Landlock binds only the calling thread. No assertion was removed.

| `simple_runtime thread --test-threads=16`, four loops at once | Hung |
|---|---|
| before | 2 of 500 |
| after | 0 of 1000 |

The test still discriminates: without `SECCOMP_FILTER_FLAG_TSYNC` it fails.

Results were measured on the commit before the rebase, with an identical patch.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 15, `source_sha=74429d68da761606c3f342959f78ca95ace33d47`, PR `#19667`):

- `cargo test -p simple-runtime --lib -- executor linux_seccomp_filter_applies_to_existing_threads`: 59/59 PASS (incl. `sandbox::linux::tests::linux_seccomp_filter_applies_to_existing_threads`).
- `test/01_unit/lib/nogc_async_mut/isolated_thread_spawn_barrier_spec.spl`: 2/2 PASS.
- `test/01_unit/runtime/linux_seccomp_reexec_no_fork_hang_prevention_spec.spl`: 2/2 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane15_2026-12-22.md`.
