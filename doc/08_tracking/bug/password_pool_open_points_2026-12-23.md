# Password pool: three costs that are left

- Status: open
- Found: 2026-12-23, in the review of the password pool (plan 4.1b)

None of them gives a wrong answer.

1. **The pump waits for the start of a worker.** `rt_privspawn_run_v1`
   (`src/runtime/runtime_privdrop_v1.c`) reads from a pipe until the child has
   started its program or failed. No other client is served meanwhile. It
   happens when a worker is replaced, at most once in 250 ms per worker, and
   later after each further failure (`_RESTART_FIRST_MS`). Not measured. Cure:
   give the pipe to the driver and take the result as a completion.
2. **One system call per waiting check and event.** `_end_reset_waiting`
   (`net_service/pump.spl`) asks for the peer address of every connection whose
   check waits, in every event, to find those that were reset. The queue has
   `workers * waiting_per_worker` places (20 by default with 5 workers), so
   that is the bound. Cure: ask only when the driver reports an event of that
   connection.
3. **A worker that ends slowly at the end of a drain stays a zombie** until the
   service itself ends: `PasswordPool.stop` sends SIGKILL and does not wait, and
   nobody asks again after the drain. A service that goes on living after
   `run_until_drained` keeps the entry. Cure: ask once more, with a limit,
   before `run_until_drained` returns.
