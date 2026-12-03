# Linux OCI provider: `intent-journal-update-failed` on 15 of 10,000 churn attempts

Date: 2026-12-03
Status: OPEN (cause not isolated)
Component: `src/lib/nogc_async_mut/container/providers/linux/oci_runtime_v1.spl`
(`_write_intent_journal`, `_save_intent`)
Found by: `test/02_integration/lib/container/oci_scripted_churn_collector_spec.spl`
(TODO 194)

## Observation

The run was the scripted no-container churn: one provider, with the journal
persisted to a private `/tmp/simpleorch-churn-collector-*` directory, doing
create, recover and destroy for each of 10,000 attempts. It used the Rust
seed interpreter (diagnostic, sha256 `35d215c03762…ff80`) and was capped
with `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`.
`/usr/bin/time -v` reported a maximum RSS of 291044 KiB.

- 9,985 attempts completed and 15 failed.
- The first failure was attempt 4229. `create` returned
  `intent-journal-update-failed; cleanup: scripted-command-not-found`.
  The native (scripted) create had succeeded, and then the second journal
  write, which records the native ID, returned false. As designed, the
  provider tried to destroy the container it had just created.
- The failures began when the host load average rose from about 15 to
  35-51 on 20 cores, caused by other lanes running native builds. Per-op
  latency rose with the load at the same time. The run took 2 h 06 min.
- At that point the journal directory held about 12,700 entries: each
  attempt leaves the journal, `.lock` and `.create.lock`.

The failing step returns false from one of these, and the run did not record
which:
`file_lock(path + ".lock", 5)` (a 5 s timeout), the re-read
`_read_bound_intent` check, `file_atomic_write_mode`, or
`directory_fsync(state_dir)`.

## Why it matters

A journal update that fails under load leaves a created native workload
without a durable native ID. The provider then cleans it up, so nothing
leaks, but the attempt fails. A durable runtime journal must not lose writes
because the host is busy.

## Next step

Make `_write_intent_journal` say which step failed in the reason, for example
`intent-journal-update-failed: lock-timeout`. Then run the collector again
under the same load:

```sh
SIMPLEORCH_SCRIPTED_CHURN_N=10000 SIMPLEORCH_CHURN_RECEIPT_DIR=<dir> \
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  bin/simple run test/02_integration/lib/container/oci_scripted_churn_collector_spec.spl
```

Also bound or prune the per-attempt `.lock` and `.create.lock` files, so a
long-lived state directory does not grow without limit.
