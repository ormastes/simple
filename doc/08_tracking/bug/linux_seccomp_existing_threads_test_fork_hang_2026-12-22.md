# Seccomp existing-threads test hangs in parallel runs

Status: verification_pending (P3), fixed in `e1e6f71dd0ae601e0a20102ed72646f7d436f00c`. Test code only.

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
