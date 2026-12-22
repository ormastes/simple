# Parallel Applications

Simple parallel code follows one default convention: the owner keeps canonical
mutable state; children read immutable input or receive explicit ownership;
children create independent results; the owner validates and commits them.

## What works in 1.0.0

| Need | Use |
|---|---|
| Run a CPU task and wait for its result | `multicore_green_spawn(task).join()`; the task returns an `i64` |
| Commit child results in a fixed order, all or nothing | `ParentCommitOwnerV1` in `std.nogc_async_mut.parent_commit_owner` |
| Return results from a child process | `ParentCommitFrameInboxV1` and `ParentCommitPipedProcessSessionV1` (`parent_commit_inbox`, `parent_commit_piped_process`), then `ParentCommitOwnerV1.commit_next_process_result` |
| Send messages to an actor | `ActorRef` from `std.actor.spawn`; its mailbox is bounded |

**Not available in 1.0.0.** Earlier versions of this guide showed
`StructuredOwnerV1`, `RuntimeStructuredTaskGroupV1`, `StructuredScalarWorker`,
`StructuredTaskFailureV1` and `structured_task_wire_words`. They are a design
(`doc/05_design/language/concurrency/parent_commit_parallel_apps.md`) and are not
in the standard library (checked 2026-12-22; commit `fcbec1c3b62` removed their
modules). Code that uses them does not compile. Their spec, `structured_owner_task_lifecycle_spec.spl`, is tagged
in-development. There is no task group with a bounded `map`, `join_all`,
`cancel_task` or `cancel_all`; keep the handles and join each of them.

## Example

Two children compute a value each and the owner commits both results:

```simple
use std.nogc_async_mut.concurrent.multicore_green.{multicore_green_spawn}
use std.nogc_async_mut.parent_commit_owner.{ParentCommitOwnerV1}
use std.common.structural.parallel_commit.{
    PARALLEL_COMMIT_SCHEMA_VERSION, ParallelCommitOrder, ParallelCommitStateV1,
    ParallelConflictPolicy, ParallelResultKind, ResultEnvelopeV1
}

fn sum_to(limit: i64) -> i64:
    var total = 0
    for n in 1..limit + 1:
        total = total + n
    total

fn patch(base_revision: i64, task_id: i64, token: i64) -> ResultEnvelopeV1:
    ResultEnvelopeV1(contract_version: PARALLEL_COMMIT_SCHEMA_VERSION,
        base_revision: base_revision, task_id: task_id, sequence: 0,
        write_region: 10 + task_id, kind: ParallelResultKind.Patch,
        payload_token: token, deterministic_key: "task-{task_id}")

fn main() -> i64:
    var owner = ParentCommitOwnerV1.create(
        ParallelCommitStateV1(revision: 1, snapshot_token: 100),
        ParallelCommitOrder.TaskIdThenSequence, ParallelConflictPolicy.Reject)

    # Each child computes its own value and hands it over at join.
    val first = multicore_green_spawn(\: sum_to(10))
    val second = multicore_green_spawn(\: sum_to(20))
    val results = [patch(1, 2, second.join()), patch(1, 1, first.join())]

    # Committed in task order, whatever order the results arrive in.
    val done = owner.commit(results, 101)
    print "ok={done.receipt.ok} revision={done.state.revision} tokens={done.receipt.ordered_payload_tokens}"

    # A result built on an old revision is refused and the state is unchanged.
    val stale = owner.commit([patch(1, 3, 7)], 102)
    print "ok={stale.receipt.ok} reason={stale.receipt.reason} revision={stale.state.revision}"
    0
```

Output:

```text
ok=true revision=2 tokens=[55, 210]
ok=false reason=stale-base-revision revision=2
```

`payload_token` stands for the result of a task and must be greater than zero.
Tokens must differ within a batch: two equal tokens refuse the whole batch with
`duplicate-result-identity`, so use an id here, not a value two tasks can share.
The owner orders and checks tokens; it does not apply them to your data. Build
the new snapshot yourself, then pass its token to `commit`; it must
differ from the current one. Two results with the same `write_region` conflict.

Do not use a raw pointer or unclassified dynamic object as a cross-domain
payload. Do not infer that two different index variables are disjoint.

## Contracts

`std.common.structural` has the common vocabulary for transfer envelopes,
storage plans, access paths, parent-commit ordering, and assurance policy:

- child-created outputs are the preferred transfer direction;
- parent-owned mutable state is an explicit consuming move;
- process, remote, and device boundaries reject an ordinary owned in-memory
  region; they require an encoded/immutable handle or device lease;
- unknown dynamic ranges overlap until proven otherwise;
- external ABI/wire/MMIO storage remains pinned.

The critical assurance policy (`ResolvedParallelPolicyV1.for_assurance`) sets
five rules. The compiler's transfer check (`boundary_transfer.spl`) enforces two
of them: no implicit parent-to-child move and no dynamic (`Any`) transport.
Bounded mailboxes, deterministic commits and frozen layout receipts are recorded
in the policy, but no compiler check reads them yet.

`commit` first checks the base revision, identity, order and conflict policy of
every result. Only a fully valid, non-empty batch advances the revision and
replaces the snapshot token. A failure returns the original state and a receipt
with the reason. `ParentCommitOwnerV1` serializes commits with a mutex. The
common function `parallel_commit_publish_envelopes` does not; a caller that uses
it directly must serialize.

## Limits

- `multicore_green_spawn` runs the task inline when the runtime has no worker
  pool; `ran_inline_fallback()` tells you.
- A running task cannot be cancelled, and a panic in a task is not turned into a
  result. Return an error value for a failure you can recover from.
- Physical layout lowering and device transfer have no end-to-end evidence yet.

## Channels and mailboxes

| Surface | Capacity in 1.0.0 |
|---|---|
| `channel_new()` in native code (C `rt_channel_new`) | unbounded: starts at 1,024 slots and grows; at most 64 open channels; not available on Windows (returns -1) |
| C `rt_channel_new_bounded` | the given limit; a full channel refuses (`rt_channel_send_checked` returns 2) |
| Rust runtime `rt_channel_new` | 256; `rt_channel_new_bounded` takes a limit |
| Bootstrap interpreter channels (Crossbeam) | unbounded |
| `green_channel_new(capacity)` | the given limit; a pure-Simple `i64` model that reports backpressure |
| `ActorMailbox` | the given limit, 256 by default; `enqueue` returns `false` when full or closed |
| `ObjectHandleCapabilityRegistryV1` | fixed slots; a pure-Simple model that no runtime or process path uses yet |

`std` has no wrapper for the bounded runtime channels. When memory must stay
bounded, use an actor mailbox or limit the number of values in flight yourself.
