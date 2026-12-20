# Typed queue acceptance

Run from the repository root with `SIMPLE_BIN` pointing to the full candidate CLI.

```sh
sh scripts/check/check-typed-queue.shs --self-test
SIMPLE_BIN="$candidate" sh scripts/check/check-typed-queue.shs
SIMPLE_BIN="$candidate" sh scripts/check/check-typed-queue.shs --api
```

The self-test checks fixture generation and the diagnostic matcher. The default
matrix checks same-file suffixes and constructors. The API matrix stages the
[firmware module](../../../examples/09_embedded/simpleos_nvme_fw/fw/nvme_queue_config.spl)
and its dependencies as separate files. It runs [one client](queue_client.spl)
with a direct selective import, then through [a re-export](queue_exports.spl).
Both routes use explicit constructors. Neither asserts imported suffix visibility.

For each route the positive control must pass semantic checking and LLVM
compilation. It writes an entry marker, then prints exactly `queue 7 64` only if
the decoded Create CQ command preserves the ID, depth, opcode and command ID.
It checks both endpoints, including equal payloads of 1, and rejects zero or
one past either device limit even for directly constructed records. This tests
command construction. Submission and completion remain separate controller tests.

Swapping the constructors while preserving payload order must report
`expected QueueId, found QueueDepth` at the first argument. Raw numbers must
report `expected QueueId, found i64` there. Both checker and compiler must exit
1 without an executable or entry marker. A missing import fails the positive
control before these cases run.

Keep the printed `build/typed-queue.*` directory with the candidate identity.
A complete API pass has 12 check/compile rows and two successful run rows in
`status.log`. The isolated Windows probe with the older deployed
`v1.0.0-rc.1` CLI stopped at the direct positive control with missing module
surfaces, including `nvme_queue_config` and `std.io_runtime`. It provides no
release qualification or negative-case credit.

## Incremental suffix scope

Run the [frontend spec](../../01_unit/compiler/frontend/compiled_unit_suffix_scope_spec.spl)
in its own process because the frontend memoizes its cache scope.

```sh
SIMPLE_LIB=src SIMPLE_BINARY="$candidate" SIMPLE_TEST_BINARY="$candidate" SIMPLE_NO_STUB_FALLBACK=1 \
  "$candidate" test test/01_unit/compiler/frontend/compiled_unit_suffix_scope_spec.spl --mode=interpreter --no-db
```

The test writes five revisions to one path in a fresh private cache. The
first two parses must miss then hit and resolve `7_qid` to `QueueId`.
Declaring `QueueDepth` with the same suffix must miss and report
`SPL-UNIT-004` naming both owners. Binding the suffix to `QueueDepth` alone
must miss and resolve to that type. Restoring the original bytes must hit
and resolve to `QueueId` with no errors.

This test covers the parser cache and nominal cast targets. Candidate
file-to-object qualification still requires one stable workspace, output path
and cache across builds. The [standalone worker](../../../src/app/bootstrap_builder/worker.spl)
sets the native, frontend and HIR cache directories under each attempt's
`work/.builder-cache`. Independent attempts cannot establish reuse.
Require a positive `[file-workers]` reuse count on a warm build, rejection
with a fresh diagnostic and no executable or entry marker after the bad edit,
then successful execution after restoring the source.
