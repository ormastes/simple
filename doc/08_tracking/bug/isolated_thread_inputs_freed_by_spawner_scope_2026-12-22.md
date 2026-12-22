# Isolated-thread inputs die with the spawner's scope

Status: closed (P2), fixed in `db605a07ef7cfac494ee627271642f8656f4ea06`. Rust runtime only; the C
owner pins the closure and shares the argument handles.

Open a transient scope, spawn, close the scope, then let the worker read. The
Rust executor did not pin the closure, and its argument copies were registered in
the spawner's scope, so the worker read freed memory: a captured 4242 read as 0,
copied text was invalid under both worker ABIs, and a wide i64 was invalid under
the value ABI.

| Case (`executor_lifetime_tests.rs`) | Before | After |
|---|---|---|
| spawn forms reading freed inputs (scope ended first) | 9 of 9 | 0 of 9 |
| detached workers with intact inputs | 0 of 2 | 2 of 2 |
| objects leaked by five refused spawns | 17 | 0 |
| result that is one of the worker's inputs, read after join | freed | valid |

Each test opens the worker's gate only after the scope has ended, and runs in its
own process so that the live-object count is exact.

**Lifetime now.** The closure and the copies are pinned until the worker is done
and its handle is joined or freed. A scope or session that ends earlier leaves
them to the last pin.

A returned input: if the spawner's scope has already ended, it moves to the
joiner's scope (without one it is permanent). Join never walks the result. A
returned text, float or boxed integer brings only itself; any other heap result
brings all of that worker's inputs, because it may refer to them.

A first version walked the result to find the inputs it referred to. Review found
that this read containers without a lock while other workers were still writing to
them: six workers sharing one array crashed in 9 of 9 runs, and joining a result of
1M texts took about 400 ms. That version never landed.
`join_does_not_walk_a_result_other_workers_mutate` fails on it in 9 of 10 runs and
in 0 of 10 now.

**Limits.**

- Without a scope or session the copies are permanent, like any other unscoped
  object, so each such spawn with a heap argument still keeps its copies.
- **New cost.** A join with no scope or session open keeps the handed-over inputs for
  the life of the process, once per join, so memory grows without bound in a loop. For
  a returned object with an enum and a text inside, that is 5 objects per join, against
  1 for a returned text. The old code freed these inputs, and could return freed ones.
  Joining inside a scope avoids it.
- Heap objects a closure captured are not pinned, in C or in Rust.
- If the spawner's scope is still open when another thread joins, a returned input
  stays with that scope and dies with it. The old code did the same.
- A worker that stores an input elsewhere (for example in a channel) does not
  extend its life past the later of the scope end and the worker's end.
- Lean proofs were not rechecked (no `lake` on this host).

Results were measured on the commit before the rebase, with an identical patch.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 15, `source_sha=74429d68da761606c3f342959f78ca95ace33d47`, PR `#19667`):

- `cargo test -p simple-runtime --lib -- executor linux_seccomp_filter_applies_to_existing_threads`: 59/59 PASS (incl. `executor::lifetime_tests`).
- `test/01_unit/lib/nogc_async_mut/isolated_thread_barrier_spec.spl`: 3/3 PASS.
- `test/01_unit/runtime/isolated_thread_inputs_lifetime_prevention_spec.spl`: 2/2 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane15_2026-12-22.md`.
