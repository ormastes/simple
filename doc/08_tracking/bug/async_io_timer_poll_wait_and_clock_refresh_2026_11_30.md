# IoDriver timer polling does not wait or refresh its clock

- **Status:** FIXED (P2) — `io_timer_wait_budget_ms_v1`, `sleep_ms(ev_timeout)`, and post-wait `_now_ms()` refresh verified in `driver.spl` with `driver_timer_wait_spec.spl` (3/3 PASS) and `driver_timer_wait_prevention_spec.spl` (3/3 PASS, seed interpreter)

The independently repaired capability-owner imports reveal a real timer bug: the actual driver example submits a 100 ms timeout, polls for up to 200 ms and returns no completion. The original example lacked an assertion, so an exit-zero-only check would hide that failure.

`IoDriver.new` starts with `_ev_fd = -2`. A timer-only queue does not register a descriptor, and `poll_count` only waits when an event loop already exists. It therefore returns immediately. The event-loop path has a second issue: the clock used to compute the wait is cached and reused after the wait, so an elapsed timer can still appear not due.

The repair keeps all mutable timer arrays in the driver owner. A private pure helper calculates the smaller of the remaining earliest deadline and remaining caller timeout, clamped to zero. An infinite caller timeout still waits only to the next finite timer. Timer-only fallback queues wait once through the existing time facade; mixed descriptor queues retain their existing routing. Every timer deadline check refreshes the clock after any preceding wait. Completion compaction and operation IDs remain unchanged.

Verification must preserve the earlier two passing pure capability cases. Run only the failed driver example plus new deterministic expired, pending, zero-budget and exact-boundary checks. Real queue tests must verify one-shot completion and retention of future timers without fragile microsecond wall-clock assertions. Native backend/provider qualification and MC/DC remain separate from the selected P1 interpreter evidence.

## Repaired evidence

The first fixed `driver_timer_wait_spec.spl` run returned exit zero with **3 declared, 3 executed, 3 passed, 0 failed, 0 skipped, 0 blocked and 0 dropped**. Its deterministic table covers overdue and exact deadlines, elapsed caller budgets, zero budgets and negative caller timeouts constrained to the next finite deadline. The real queue retains a future timer under both timeout-zero and max-count-zero polling, and closes it explicitly. The original 100 ms source example now delivers the submitted operation and does not deliver it twice.

The two already-passing capability-model scenarios were not repeated. The actual red timer scenario moved from the capability-import regression to its own timer regression rather than dropping its assertions. The private budget helper is tested in the exact same-file owner context, without a public clock-injection API. Existing array ownership and queue compaction remain unchanged.

Receipt: `build/verify/windows-whole-tests-20261130/io-timer-wait/fixed-1.log` (33,248 ms test duration). Producer SHA-256: `6a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b`, canonical Simple runner, P1 interpreter diagnostic, no Rust runner override. Actual native epoll/IOCP waiting and MC/DC probes are not claimed.
