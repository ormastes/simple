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
