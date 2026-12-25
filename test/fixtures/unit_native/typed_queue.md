# Typed queue acceptance

```sh
sh scripts/check/check-typed-queue.shs --self-test
```

The self-test checks fixture generation and the diagnostic matcher.

## Managed native qualification

From a clean checkout, use the resolver receipt for an admitted producer
(Phase 3 or 4) and the Phase 4 or later full CLI it supplied. Use the producer
commit and SHA-256 for the producer fields. Use the full CLI's SHA-256 for
`--cli-digest`. Its source commit must match the checkout's HEAD.

Supply the matching SPipe build runner, canonical manifest writer, readable
worker template, verified core runtime bundle directory and approved task
memory limit in bytes. The adapter needs Node.js 20 or later and uses zip
and unzip on Linux or System32 tar.exe on Windows.

```sh
TYPED_QUEUE_RUNNER="$simple_build_runner" TYPED_QUEUE_WRITER="$manifest_writer" \
  TYPED_QUEUE_TEMPLATE="$worker_template" TYPED_QUEUE_RUNTIME="$runtime_bundle" \
  TYPED_QUEUE_MEMORY_BYTES="$memory_bytes" \
  sh scripts/check/run-whole-test-lanes.shs --lane typed-queue --mode native \
    --compiler "$candidate" --cli-digest "$cli_digest" \
    --source-commit "$(git rev-parse HEAD)" --compiler-source-commit "$compiler_source_commit" \
    --producer-phase "$producer_phase" --producer-digest "$producer_digest" \
    --producer-source-commit "$producer_source_commit" --results-dir "$results_dir"
```

The lane disables stub fallback and runs both LLVM file-to-object matrices.
It invokes the API matrix with `--api` internally. The optional
`TYPED_QUEUE_LINUX_DELEGATED_CGROUP` selects an existing admitted delegated
directory on Linux. The optional `--results-dir` override keeps both
matrices' logs and SDN receipts under `$results_dir`.

The local matrix checks same-file suffixes and constructors. The API matrix stages the
[firmware module](../../../examples/09_embedded/simpleos_nvme_fw/fw/nvme_queue_config.spl)
and its dependencies as separate files. It runs [one client](queue_client.spl)
with a direct selective import, then through [a re-export](queue_exports.spl).
Both routes use explicit constructors in their positive controls.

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

For each import route, two variants replace one constructor with its
corresponding suffix literal. The checker must report E1011 for the unresolved
`qid` or `qdepth` type. The native compile log must place that error at the
literal. Both commands must exit 1 and leave the entry marker and executable
absent.

The [generic client](queue_generic_client.spl) passes each field of an imported
`QueueConfig` through an array and an identity callback. The valid case checks
the returned ID and depth before printing `queue 7 64`. The other cases swap the
two callback results or replace only the ID with a raw `7`. Both checker and
native compiler must reject the first argument of `configure_queue` with the
corresponding type mismatch and leave no executable or entry marker.

Keep the printed `build/typed-queue.*` directory with the candidate identity.
A complete API pass has 30 check/compile rows and four successful run rows in
`status.log`. The isolated Windows probe with the older deployed
`v1.0.0-rc.1` CLI stopped at the direct positive control with missing module
surfaces, including `nvme_queue_config` and `std.io_runtime`. It provides no
release qualification or negative-case credit.

### Hosted run

Dispatch `whole-test-lanes.yml` with `lanes=typed-queue` and
`typed_queue_memory_bytes`, the approved task limit. It has no default and must
fit in the runner's available memory, because tasks get no swap. The dispatch
commit must contain this workflow.

The run needs a qualified Linux producer, from a release candidate or the
`actions_producer_*` inputs. As of 2026-12-24 there is none, so a dispatch stops
at the resolver. Prefer a Phase 4 producer at the dispatch commit: otherwise the
resolver rebuilds Phase 4, and nothing shows that fits its 45-minute limit.

Separate jobs build the manifest writer and Linux worker with the admitted CLI,
and build and freeze the hosted runtime from the same checkout. The lane checks
each input's receipt, generates the template at its final path, and runs under
a delegated user cgroup. A missing input or delegation publishes a blocked
receipt with zero executions. No hosted native run has passed yet.

```sh
sh scripts/check/prepare-typed-queue-inputs.shs --selftest
```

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

This test covers the parser cache and nominal cast targets.

### Managed native incremental gate

Run from a full checkout at the admitted full CLI's source commit. Use the
CLI digest from the resolver receipt and the matching runtime directory with
its frozen `hosted-runtime.env` authority. The manifest writer pins Node as
the job producer. The [worker](../../../src/app/bootstrap_builder/worker.spl)
owns the workspace and caches for one attempt.

```sh
node scripts/check/check-typed-queue-incremental.cjs \
  --source-commit "$(git rev-parse HEAD)" --compiler "$candidate" \
  --compiler-sha256 "$cli_digest" --runner "$simple_build_runner" \
  --writer "$manifest_writer" --template "$worker_template" \
  --runtime "$runtime_bundle" --memory-bytes "$memory_bytes"
```

The [gate](../../../scripts/check/check-typed-queue-incremental.cjs) keeps
the same LLVM file-to-object command, source path, unit cache and output
path. Native SCV refreshes the source inventory in the private work directory.
The gate moves each successful executable and entry marker aside before
rebuilding. After the cold build it also moves the private `warm-artifact-v2`
directory aside if present so a final artifact hit cannot skip unit receipts.

1. The cold build must recompile the queue unit and execute it.
2. The unchanged build must report full reuse and the same queue snapshot
   path and unit cache key. Both executions must write `entered` and print
   exactly `queue 7 64`.
3. Exchange the suffix owners in the declarations, leaving the call untouched.
   The build must exit 1 at the first argument with `expected QueueId, found
   QueueDepth`, no executable and no marker.
4. Restore the original declarations and require successful execution and
   the marker again. The coordinator may invalidate the entire scope on
   an edit. This gate claims reuse only for the unchanged build.

Add `--case imported-api` to the managed command for a separate run.
The worker splits this fixture into `queue_api.spl` and a fixed
`typed_queue.spl` client that uses explicit constructors. The cold and warm
logs must identify both units in the same snapshot, with each cache key
unchanged. Only the provider's first parameter changes from `QueueId` to
`QueueDepth`. The client must fail at the first argument with
`expected QueueDepth, found QueueId`, exit 1, and leave no executable or
entry marker. Restoring the provider must restore the successful run.
The archive retains the client bytes for all four phases. This case allows
whole-scope invalidation and tests the imported signature. The separate
`--api` matrix checks suffix visibility.
Its two scope cases compile separate submission and completion providers
that each declare their own _qid suffix. The client checks both payloads
before entering configure_queue. Passing the CompletionId to the QueueId
parameter must fail at the first argument without publishing an executable
or writing the function-entry marker.

Retain the printed `build/queue-incremental.*` directory with its manifest,
manager receipt, `identity.sdn` source and tool hashes, and verified
`published/queue-evidence.zip`. The separate command
`node --test scripts/check/test-typed-queue-focused.cjs` checks synthetic
controls only. It provides no candidate qualification.
