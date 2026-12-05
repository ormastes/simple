# Cache daemon: a parked waiter is always woken

> Purpose: When several compile processes ask the cache daemon for the same

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 16 | 16 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Cache daemon: a parked waiter is always woken

Purpose: When several compile processes ask the cache daemon for the same

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/cache_daemon_wake_on_publish_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: When several compile processes ask the cache daemon for the same
artifact, one of them produces it (the leader) and the others park (the
waiters). A waiter does not poll: it blocks until the daemon writes its reply
file. This manual states that the daemon's request loop answers every parked
waiter, including when the reply cannot be written the first time and when two
requests use the same request id.
Audience: build-runner and cache-daemon engineers.

## What the reader can rely on
- When the leader publishes, every waiter gets exactly one reply: `ready` with
  the leader's bytes, or `failed` when the leader produced nothing.
- A reply the daemon could not write is kept and written again on each later
  pass of the request loop until it succeeds. The leader's own completion is
  still acknowledged at once.
- A reply that stays unwritable for the whole flight timeout
  (`SIMPLE_CACHE_FLIGHT_TIMEOUT_MS`) is given up, so the daemon does not keep
  wake work for a requester that is gone. If it was the bytes that could not be
  written, the waiter is told `blob-write-failed` once, so it produces them
  itself.
- A waiter promoted to leader after its leader fell silent is told so the same
  way; that reply is also kept until it can be written.
- A request that reuses the id of a waiter that is still parked is refused
  with `duplicate-id`; the first waiter keeps its place and is still answered.
- The daemon loop does not shut down while a reply is still waiting to be
  written.

## Compatibility and limitations
Design step: section 19, row S1-5, and test T-SF1 of section 20, of
doc/05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md.
Plan: doc/03_plan/compiler/cache/pseudo_immutable_cache_impl_plan.md.
Concurrency rule: doc/04_architecture/language/concurrency/concurrency_architecture.md
(one loop owns the daemon host; replies are published by temp file and rename).
A reply is made unwritable here by putting a directory where its reply file
must go; the scenario then removes that directory. A waiter whose own reply
bytes cannot be written is sent `blob-write-failed` only when its reply is
given up; until then the reply is retried. Waiters inside one process
that hold a single-flight Future are outside this manual.

## Scenarios

### Waking parked waiters when the leader publishes

#### when the leader publishes its bytes

#### each waiter gets one ready reply carrying the leader's bytes

- One leader and two waiters join the same artifact
   - Expected: cache_queue_field_v1(lead, "role") equals `"1")  # oracle: role 1 is the leader`
   - Expected: join(host, "sha256:a1", "wa", dir + "/wa", T_WAITER_JOIN) equals ``
   - Expected: join(host, "sha256:a1", "wb", dir + "/wb", T_WAITER_JOIN) equals ``
- The leader completes with its two-byte artifact
   - Expected: rt_file_write_text(dir + "/artifact.bin", LEADER_BLOB_TEXT) is true
   - Expected: cache_queue_field_v1(done, "status") equals `ok`
- Observe a ready reply and the bytes for both waiters, and nobody left parked
   - Expected: reply_status(dir + "/wa") equals `ready`
   - Expected: reply_status(dir + "/wb") equals `ready`
   - Expected: file_read_bytes(dir + "/wa.blob").len() equals `LEADER_BLOB_BYTES`
   - Expected: file_read_bytes(dir + "/wb.blob").len() equals `LEADER_BLOB_BYTES`
   - Expected: host.parked_waiters.len() equals `0)  # oracle: no waiter is still parked`
   - Expected: host.undelivered_replies.len() equals `0)  # oracle: no reply is waiting to be written`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("One leader and two waiters join the same artifact")
val dir = scenario_dir("ready")
val host = admitted_host()
val lead = join(host, "sha256:a1", "lead", dir + "/lead", T_LEADER_JOIN)
expect(cache_queue_field_v1(lead, "role")).to_equal("1")  # oracle: role 1 is the leader
expect(join(host, "sha256:a1", "wa", dir + "/wa", T_WAITER_JOIN)).to_equal("")
expect(join(host, "sha256:a1", "wb", dir + "/wb", T_WAITER_JOIN)).to_equal("")
step("The leader completes with its two-byte artifact")
expect(rt_file_write_text(dir + "/artifact.bin", LEADER_BLOB_TEXT)).to_equal(true)
val done = complete(host, "sha256:a1", "lead", dir + "/artifact.bin", dir + "/done", T_COMPLETE)
expect(cache_queue_field_v1(done, "status")).to_equal("ok")
step("Observe a ready reply and the bytes for both waiters, and nobody left parked")
expect(reply_status(dir + "/wa")).to_equal("ready")
expect(reply_status(dir + "/wb")).to_equal("ready")
expect(file_read_bytes(dir + "/wa.blob").len()).to_equal(LEADER_BLOB_BYTES)
expect(file_read_bytes(dir + "/wb.blob").len()).to_equal(LEADER_BLOB_BYTES)
expect(host.parked_waiters.len()).to_equal(0)  # oracle: no waiter is still parked
expect(host.undelivered_replies.len()).to_equal(0)  # oracle: no reply is waiting to be written
```

</details>

#### when a waiter's reply cannot be written at the moment the leader fails

<details>
<summary>Advanced: the reply is kept, the leader is acknowledged, and the next loop pass delivers it</summary>

#### the reply is kept, the leader is acknowledged, and the next loop pass delivers it

- A leader joins, and a waiter whose reply file is blocked
   - Expected: join(host, "sha256:b1", "waiter", late_reply, T_WAITER_JOIN) equals ``
   - Expected: block_reply(late_reply) is true
- The leader completes without an artifact
   - Expected: cache_queue_field_v1(done, "status") equals `ok`
- Observe that the waiter's reply was not written but is kept by the daemon
   - Expected: reply_written(late_reply) is false
   - Expected: host.undelivered_replies.len() equals `1)  # oracle: the one waiter's reply is kept`
- The block is removed and the request loop makes its next pass
   - Expected: unblock_reply(late_reply) is true
- Observe the failed reply the waiter was owed, and nothing left to deliver
   - Expected: reply_status(late_reply) equals `failed`
   - Expected: host.undelivered_replies.len() equals `0)  # oracle: the kept reply was delivered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A leader joins, and a waiter whose reply file is blocked")
val dir = scenario_dir("retry_failed")
val host = admitted_host()
val _lead = join(host, "sha256:b1", "lead", dir + "/lead", T_LEADER_JOIN)
val late_reply = dir + "/waiter"
expect(join(host, "sha256:b1", "waiter", late_reply, T_WAITER_JOIN)).to_equal("")
expect(block_reply(late_reply)).to_equal(true)
step("The leader completes without an artifact")
val done = complete(host, "sha256:b1", "lead", "", dir + "/done", T_COMPLETE)
expect(cache_queue_field_v1(done, "status")).to_equal("ok")
step("Observe that the waiter's reply was not written but is kept by the daemon")
expect(reply_written(late_reply)).to_equal(false)
expect(host.undelivered_replies.len()).to_equal(1)  # oracle: the one waiter's reply is kept
step("The block is removed and the request loop makes its next pass")
expect(unblock_reply(late_reply)).to_equal(true)
val _served = cache_daemon_serve_queue_once_v1(host, dir, T_NEXT_PASS)
step("Observe the failed reply the waiter was owed, and nothing left to deliver")
expect(reply_status(late_reply)).to_equal("failed")
expect(host.undelivered_replies.len()).to_equal(0)  # oracle: the kept reply was delivered
```

</details>


</details>

#### a kept ready reply is delivered with the leader's bytes once it can be written

- A leader joins, and a waiter whose reply file is blocked
   - Expected: join(host, "sha256:b2", "waiter", late_reply, T_WAITER_JOIN) equals ``
   - Expected: block_reply(late_reply) is true
- The leader completes with its two-byte artifact
   - Expected: rt_file_write_text(dir + "/artifact.bin", LEADER_BLOB_TEXT) is true
   - Expected: reply_written(late_reply) is false
- A loop pass while the reply is still blocked keeps it
   - Expected: host.undelivered_replies.len() equals `1)  # oracle: still kept, not dropped`
- The block is removed and the next pass delivers reply and bytes
   - Expected: unblock_reply(late_reply) is true
   - Expected: reply_status(late_reply) equals `ready`
   - Expected: file_read_bytes(late_reply + ".blob").len() equals `LEADER_BLOB_BYTES`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A leader joins, and a waiter whose reply file is blocked")
val dir = scenario_dir("retry_ready")
val host = admitted_host()
val _lead = join(host, "sha256:b2", "lead", dir + "/lead", T_LEADER_JOIN)
val late_reply = dir + "/waiter"
expect(join(host, "sha256:b2", "waiter", late_reply, T_WAITER_JOIN)).to_equal("")
expect(block_reply(late_reply)).to_equal(true)
step("The leader completes with its two-byte artifact")
expect(rt_file_write_text(dir + "/artifact.bin", LEADER_BLOB_TEXT)).to_equal(true)
val _done = complete(host, "sha256:b2", "lead", dir + "/artifact.bin", dir + "/done", T_COMPLETE)
expect(reply_written(late_reply)).to_equal(false)
step("A loop pass while the reply is still blocked keeps it")
val _early = cache_daemon_serve_queue_once_v1(host, dir, T_NEXT_PASS)
expect(host.undelivered_replies.len()).to_equal(1)  # oracle: still kept, not dropped
step("The block is removed and the next pass delivers reply and bytes")
expect(unblock_reply(late_reply)).to_equal(true)
val _served = cache_daemon_serve_queue_once_v1(host, dir, T_NEXT_PASS)
expect(reply_status(late_reply)).to_equal("ready")
expect(file_read_bytes(late_reply + ".blob").len()).to_equal(LEADER_BLOB_BYTES)
```

</details>

#### when a reply stays unwritable for the whole flight timeout

#### rejects further retries: the reply is given up after the timeout

- A waiter's reply file stays blocked
   - Expected: join(host, "sha256:c1", "waiter", dir + "/waiter", T_WAITER_JOIN) equals ``
   - Expected: block_reply(dir + "/waiter") is true
   - Expected: host.undelivered_replies.len() equals `1)  # oracle: kept while the timeout runs`
- A loop pass after the flight timeout
   - Expected: host.undelivered_replies.len() equals `0)  # oracle: given up, nothing kept`
   - Expected: reply_written(dir + "/waiter") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A waiter's reply file stays blocked")
val dir = scenario_dir("give_up")
val host = admitted_host()
val _lead = join(host, "sha256:c1", "lead", dir + "/lead", T_LEADER_JOIN)
expect(join(host, "sha256:c1", "waiter", dir + "/waiter", T_WAITER_JOIN)).to_equal("")
expect(block_reply(dir + "/waiter")).to_equal(true)
val _done = complete(host, "sha256:c1", "lead", "", dir + "/done", T_COMPLETE)
expect(host.undelivered_replies.len()).to_equal(1)  # oracle: kept while the timeout runs
step("A loop pass after the flight timeout")
val _served = cache_daemon_serve_queue_once_v1(host, dir, T_AFTER_TIMEOUT)
expect(host.undelivered_replies.len()).to_equal(0)  # oracle: given up, nothing kept
expect(reply_written(dir + "/waiter")).to_equal(false)
```

</details>

#### when the leader falls silent and its oldest waiter is promoted

#### the promotion reply is kept until it can be written, then names the waiter leader

- A leader joins and then never completes; its waiter's reply file is blocked
   - Expected: join(host, "sha256:d1", "waiter", late_reply, T_WAITER_JOIN) equals ``
   - Expected: block_reply(late_reply) is true
- A loop pass after the flight timeout promotes the waiter
   - Expected: reply_written(late_reply) is false
   - Expected: host.undelivered_replies.len() equals `1)  # oracle: the promotion reply is kept`
- The block is removed and the next pass delivers the promotion
   - Expected: unblock_reply(late_reply) is true
   - Expected: reply_field(late_reply, "role") equals `"1")  # oracle: role 1 is the leader`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A leader joins and then never completes; its waiter's reply file is blocked")
val dir = scenario_dir("promote")
val host = admitted_host()
val _lead = join(host, "sha256:d1", "lead", dir + "/lead", T_LEADER_JOIN)
val late_reply = dir + "/waiter"
expect(join(host, "sha256:d1", "waiter", late_reply, T_WAITER_JOIN)).to_equal("")
expect(block_reply(late_reply)).to_equal(true)
step("A loop pass after the flight timeout promotes the waiter")
val _promoted = cache_daemon_serve_queue_once_v1(host, dir, T_AFTER_TIMEOUT)
expect(reply_written(late_reply)).to_equal(false)
expect(host.undelivered_replies.len()).to_equal(1)  # oracle: the promotion reply is kept
step("The block is removed and the next pass delivers the promotion")
expect(unblock_reply(late_reply)).to_equal(true)
val _served = cache_daemon_serve_queue_once_v1(host, dir, T_AFTER_TIMEOUT)
expect(reply_field(late_reply, "role")).to_equal("1")  # oracle: role 1 is the leader
```

</details>

#### when a second request reuses the id of a parked waiter

#### rejects the duplicate and still answers the first waiter

- A leader and a waiter join; a second request arrives with the waiter's id
   - Expected: join(host, "sha256:e1", "waiter", dir + "/first", T_WAITER_JOIN) equals ``
   - Expected: cache_queue_field_v1(second, "reason") equals `duplicate-id`
- The leader completes without an artifact
- Observe that the first waiter was answered
   - Expected: reply_status(dir + "/first") equals `failed`
   - Expected: host.parked_waiters.len() equals `0)  # oracle: no waiter is still parked`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A leader and a waiter join; a second request arrives with the waiter's id")
val dir = scenario_dir("duplicate")
val host = admitted_host()
val _lead = join(host, "sha256:e1", "lead", dir + "/lead", T_LEADER_JOIN)
expect(join(host, "sha256:e1", "waiter", dir + "/first", T_WAITER_JOIN)).to_equal("")
val second = join(host, "sha256:e1", "waiter", dir + "/second", T_WAITER_JOIN)
expect(cache_queue_field_v1(second, "reason")).to_equal("duplicate-id")
step("The leader completes without an artifact")
val _done = complete(host, "sha256:e1", "lead", "", dir + "/done", T_COMPLETE)
step("Observe that the first waiter was answered")
expect(reply_status(dir + "/first")).to_equal("failed")
expect(host.parked_waiters.len()).to_equal(0)  # oracle: no waiter is still parked
```

</details>

#### when a waiter's bytes cannot be written

#### fails to deliver the bytes at first, keeps the reply, and delivers both once they can be written

- A leader joins, and a waiter whose bytes file is blocked
   - Expected: join(host, "sha256:g1", "waiter", dir + "/waiter", T_WAITER_JOIN) equals ``
   - Expected: dir_create_all(dir + "/waiter.blob") is true
- The leader completes with its two-byte artifact
   - Expected: rt_file_write_text(dir + "/artifact.bin", LEADER_BLOB_TEXT) is true
   - Expected: reply_written(dir + "/waiter") is false
   - Expected: host.undelivered_replies.len() equals `1)  # oracle: the one waiter's reply is kept`
- The block is removed and the next pass delivers reply and bytes
   - Expected: dir_remove(dir + "/waiter.blob", false) is true
   - Expected: reply_status(dir + "/waiter") equals `ready`
   - Expected: file_read_bytes(dir + "/waiter.blob").len() equals `LEADER_BLOB_BYTES`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A leader joins, and a waiter whose bytes file is blocked")
val dir = scenario_dir("bytes_blocked")
val host = admitted_host()
val _lead = join(host, "sha256:g1", "lead", dir + "/lead", T_LEADER_JOIN)
expect(join(host, "sha256:g1", "waiter", dir + "/waiter", T_WAITER_JOIN)).to_equal("")
expect(dir_create_all(dir + "/waiter.blob")).to_equal(true)
step("The leader completes with its two-byte artifact")
expect(rt_file_write_text(dir + "/artifact.bin", LEADER_BLOB_TEXT)).to_equal(true)
val _done = complete(host, "sha256:g1", "lead", dir + "/artifact.bin", dir + "/done", T_COMPLETE)
expect(reply_written(dir + "/waiter")).to_equal(false)
expect(host.undelivered_replies.len()).to_equal(1)  # oracle: the one waiter's reply is kept
step("The block is removed and the next pass delivers reply and bytes")
expect(dir_remove(dir + "/waiter.blob", false)).to_equal(true)
val _served = cache_daemon_serve_queue_once_v1(host, dir, T_NEXT_PASS)
expect(reply_status(dir + "/waiter")).to_equal("ready")
expect(file_read_bytes(dir + "/waiter.blob").len()).to_equal(LEADER_BLOB_BYTES)
```

</details>

#### fails for good after the flight timeout and tells the waiter its bytes failed

- A waiter's bytes file stays blocked while the leader completes with an artifact
   - Expected: join(host, "sha256:g2", "waiter", dir + "/waiter", T_WAITER_JOIN) equals ``
   - Expected: dir_create_all(dir + "/waiter.blob") is true
   - Expected: rt_file_write_text(dir + "/artifact.bin", LEADER_BLOB_TEXT) is true
   - Expected: host.undelivered_replies.len() equals `1)  # oracle: kept while the timeout runs`
- A loop pass after the flight timeout gives the reply up
- Observe that the waiter was told to produce the bytes itself
   - Expected: host.undelivered_replies.len() equals `0)  # oracle: given up, nothing kept`
   - Expected: reply_status(dir + "/waiter") equals `error`
   - Expected: reply_field(dir + "/waiter", "reason") equals `blob-write-failed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A waiter's bytes file stays blocked while the leader completes with an artifact")
val dir = scenario_dir("bytes_given_up")
val host = admitted_host()
val _lead = join(host, "sha256:g2", "lead", dir + "/lead", T_LEADER_JOIN)
expect(join(host, "sha256:g2", "waiter", dir + "/waiter", T_WAITER_JOIN)).to_equal("")
expect(dir_create_all(dir + "/waiter.blob")).to_equal(true)
expect(rt_file_write_text(dir + "/artifact.bin", LEADER_BLOB_TEXT)).to_equal(true)
val _done = complete(host, "sha256:g2", "lead", dir + "/artifact.bin", dir + "/done", T_COMPLETE)
expect(host.undelivered_replies.len()).to_equal(1)  # oracle: kept while the timeout runs
step("A loop pass after the flight timeout gives the reply up")
val _served = cache_daemon_serve_queue_once_v1(host, dir, T_AFTER_TIMEOUT)
step("Observe that the waiter was told to produce the bytes itself")
expect(host.undelivered_replies.len()).to_equal(0)  # oracle: given up, nothing kept
expect(reply_status(dir + "/waiter")).to_equal("error")
expect(reply_field(dir + "/waiter", "reason")).to_equal("blob-write-failed")
```

</details>

#### when the leader names an artifact file that does not exist

#### fails the production: the waiter gets a failed reply, not missing bytes

- A leader completes naming a bytes file nobody wrote
   - Expected: join(host, "sha256:g3", "waiter", dir + "/waiter", T_WAITER_JOIN) equals ``
   - Expected: cache_queue_field_v1(done, "status") equals `ok`
   - Expected: reply_status(dir + "/waiter") equals `failed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A leader completes naming a bytes file nobody wrote")
val dir = scenario_dir("missing_artifact")
val host = admitted_host()
val _lead = join(host, "sha256:g3", "lead", dir + "/lead", T_LEADER_JOIN)
expect(join(host, "sha256:g3", "waiter", dir + "/waiter", T_WAITER_JOIN)).to_equal("")
val done = complete(host, "sha256:g3", "lead", dir + "/no_such_artifact.bin", dir + "/done", T_COMPLETE)
expect(cache_queue_field_v1(done, "status")).to_equal("ok")
expect(reply_status(dir + "/waiter")).to_equal("failed")
```

</details>

### Request files served by one loop pass

#### when a leader and then a waiter leave request files in the queue

#### the leader is answered at once and the waiter is parked without a reply

- A leader's join request file is served
   - Expected: cache_daemon_serve_queue_once_v1(host, dir, T_LEADER_JOIN) equals `1)  # oracle: one request file served`
   - Expected: reply_field(dir + "/lead", "role") equals `"1")  # oracle: role 1 is the leader`
   - Expected: request_pending(dir, "lead") is false
- A waiter's join request file is served: consumed, parked, no reply yet
   - Expected: cache_daemon_serve_queue_once_v1(host, dir, T_WAITER_JOIN) equals `1)  # oracle: one request file served`
   - Expected: request_pending(dir, "wait") is false
   - Expected: reply_written(dir + "/wait") is false
   - Expected: host.parked_waiters.len() equals `1)  # oracle: the waiter is parked`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A leader's join request file is served")
val dir = scenario_dir("files")
val host = admitted_host()
expect(rt_file_write_text(dir + "/lead.req",
    request(["op: join", "kind: tldr", "digest: sha256:h1", "id: lead"]))).to_equal(true)
expect(cache_daemon_serve_queue_once_v1(host, dir, T_LEADER_JOIN)).to_equal(1)  # oracle: one request file served
expect(reply_field(dir + "/lead", "role")).to_equal("1")  # oracle: role 1 is the leader
expect(request_pending(dir, "lead")).to_equal(false)
step("A waiter's join request file is served: consumed, parked, no reply yet")
expect(rt_file_write_text(dir + "/wait.req",
    request(["op: join", "kind: tldr", "digest: sha256:h1", "id: wait"]))).to_equal(true)
expect(cache_daemon_serve_queue_once_v1(host, dir, T_WAITER_JOIN)).to_equal(1)  # oracle: one request file served
expect(request_pending(dir, "wait")).to_equal(false)
expect(reply_written(dir + "/wait")).to_equal(false)
expect(host.parked_waiters.len()).to_equal(1)  # oracle: the waiter is parked
```

</details>

#### when the answer to a request file cannot be written

#### fails to consume the request, so the next pass serves it again

- An unknown operation arrives as a request file whose reply file is blocked
   - Expected: rt_file_write_text(dir + "/odd.req", request(["op: no-such-operation"])) is true
   - Expected: block_reply(dir + "/odd") is true
   - Expected: cache_daemon_serve_queue_once_v1(host, dir, T_LEADER_JOIN) equals `0)  # oracle: nothing counted as served`
   - Expected: request_pending(dir, "odd") is true
- The block is removed and the next pass answers and consumes it
   - Expected: unblock_reply(dir + "/odd") is true
   - Expected: cache_daemon_serve_queue_once_v1(host, dir, T_WAITER_JOIN) equals `1)  # oracle: one request file served`
   - Expected: reply_field(dir + "/odd", "reason") equals `unknown-op`
   - Expected: request_pending(dir, "odd") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("An unknown operation arrives as a request file whose reply file is blocked")
val dir = scenario_dir("files_blocked")
val host = admitted_host()
expect(rt_file_write_text(dir + "/odd.req", request(["op: no-such-operation"]))).to_equal(true)
expect(block_reply(dir + "/odd")).to_equal(true)
expect(cache_daemon_serve_queue_once_v1(host, dir, T_LEADER_JOIN)).to_equal(0)  # oracle: nothing counted as served
expect(request_pending(dir, "odd")).to_equal(true)
step("The block is removed and the next pass answers and consumes it")
expect(unblock_reply(dir + "/odd")).to_equal(true)
expect(cache_daemon_serve_queue_once_v1(host, dir, T_WAITER_JOIN)).to_equal(1)  # oracle: one request file served
expect(reply_field(dir + "/odd", "reason")).to_equal("unknown-op")
expect(request_pending(dir, "odd")).to_equal(false)
```

</details>

### Requests the daemon refuses

#### when a request cannot be honoured

#### rejects a request without the protocol header

- Send text that does not start with the request header
   - Expected: cache_queue_field_v1(reply, "reason") equals `bad-header`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Send text that does not start with the request header")
val host = admitted_host()
val reply = cache_daemon_handle_request_v1(host, "op: join\n", "", T_LEADER_JOIN)
expect(cache_queue_field_v1(reply, "reason")).to_equal("bad-header")
```

</details>

#### rejects a completion from a request that is not the leader

- A leader joins; another request id tries to complete its flight
   - Expected: cache_queue_field_v1(reply, "reason") equals `not-leader`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A leader joins; another request id tries to complete its flight")
val dir = scenario_dir("not_leader")
val host = admitted_host()
val _lead = join(host, "sha256:i1", "lead", dir + "/lead", T_LEADER_JOIN)
val reply = complete(host, "sha256:i1", "intruder", "", dir + "/intruder", T_COMPLETE)
expect(cache_queue_field_v1(reply, "reason")).to_equal("not-leader")
```

</details>

#### rejects opening a view of an entry the daemon has no record of

- Ask to pin a view of a version nobody published
   - Expected: cache_queue_field_v1(reply, "reason") equals `unknown-entry`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Ask to pin a view of a version nobody published")
val host = admitted_host()
val reply = cache_daemon_handle_request_v1(host,
    request(["op: open", "branch: main", "source: a.spl", "digest: sha256:j1"]), "", T_LEADER_JOIN)
expect(cache_queue_field_v1(reply, "reason")).to_equal("unknown-entry")
```

</details>

#### rejects a budgeted join while the daemon is not admitting work

- Send a join that names its budget row to a daemon that has not opened admission
   - Expected: cache_queue_field_v1(reply, "reason") equals `not-admitted`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Send a join that names its budget row to a daemon that has not opened admission")
val closed = CacheDaemonHost.create(daemon_config_new("w.pid", "w.sock", 1000), 0)
val reply = cache_daemon_handle_request_v1(closed,
    request(["op: join", "kind: tldr", "digest: sha256:k1", "id: lead", "branch: main", "source: a.spl"]),
    "", T_LEADER_JOIN)
expect(cache_queue_field_v1(reply, "reason")).to_equal("not-admitted")
```

</details>

### Daemon loop shutdown with a reply still to deliver

#### when the idle window has elapsed but a reply is still kept

#### fails to shut down until the reply is delivered or given up

- Keep one blocked reply, owed from now on the real clock, with a short flight timeout
   - Expected: join(host, "sha256:f1", "waiter", dir + "/waiter", T_WAITER_JOIN) equals ``
   - Expected: block_reply(dir + "/waiter") is true
   - Expected: host.undelivered_replies.len() equals `1)  # oracle: kept before the loop starts`
- Mark the daemon idle for longer than its idle window, then run the loop to its end
- Observe that the loop outlived the flight timeout and ended with nothing kept
   - Expected: ended_at - owed_at >= SHORT_FLIGHT_TIMEOUT_MS is true
   - Expected: host.undelivered_replies.len() equals `0)  # oracle: nothing kept at shutdown`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Keep one blocked reply, owed from now on the real clock, with a short flight timeout")
val dir = scenario_dir("shutdown")
val host = admitted_host()
val _lead = join(host, "sha256:f1", "lead", dir + "/lead", T_LEADER_JOIN)
expect(join(host, "sha256:f1", "waiter", dir + "/waiter", T_WAITER_JOIN)).to_equal("")
expect(block_reply(dir + "/waiter")).to_equal(true)
val owed_at = time_now_monotonic_ms()
val _done = complete(host, "sha256:f1", "lead", "", dir + "/done", owed_at)
expect(host.undelivered_replies.len()).to_equal(1)  # oracle: kept before the loop starts
env_set(FLIGHT_TIMEOUT_ENV, "{SHORT_FLIGHT_TIMEOUT_MS}")
step("Mark the daemon idle for longer than its idle window, then run the loop to its end")
host.lifecycle.idle_since_ms = owed_at - IDLE_WINDOW_ELAPSED_MS
val _served = cache_daemon_run_queue_v1(host, dir, LOOP_POLL_MS)
val ended_at = time_now_monotonic_ms()
env_set(FLIGHT_TIMEOUT_ENV, "{FLIGHT_TIMEOUT_MS}")
step("Observe that the loop outlived the flight timeout and ended with nothing kept")
expect(ended_at - owed_at >= SHORT_FLIGHT_TIMEOUT_MS).to_equal(true)
expect(host.undelivered_replies.len()).to_equal(0)  # oracle: nothing kept at shutdown
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 16 |
| Active scenarios | 16 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `ba86f9d832853659930b228a0a0e8ead6bfe7b63a286cc0f716588a81813db34`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ba86f9d832853659930b228a0a0e8ead6bfe7b63a286cc0f716588a81813db34`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ba86f9d832853659930b228a0a0e8ead6bfe7b63a286cc0f716588a81813db34`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **88/100**; effective score: **88/100**; blockers: **0**.

SSpec documentization score: 88/100
source: 01_unit/compiler/driver/cache_daemon_wake_on_publish_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/cache_daemon_wake_on_publish_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=80 evidence=70 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/driver/cache_daemon_wake_on_publish_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/driver/cache_daemon_wake_on_publish_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
01_unit/compiler/driver/cache_daemon_wake_on_publish_spec.spl:122:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'each waiter gets one ready reply carrying the leader's bytes' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/cache_daemon_wake_on_publish_spec.spl:144:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'the reply is kept, the leader is acknowledged, and the next loop pass delivers it' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/cache_daemon_wake_on_publish_spec.spl:165:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'a kept ready reply is delivered with the leader's bytes once it can be written' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/driver/cache_daemon_wake_on_publish_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/driver/cache_daemon_wake_on_publish_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, traceability, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
