# P4 `simple test` fails a green two-example spec: no parseable summary, or a false memory-limit kill

- **Date:** 2026-12-01
- **Status:** open (measured)
- **Area:** pure-Simple test runner (`src/lib/nogc_sync_mut/test_runner/`, `src/app/test_runner_new/`)
- **Seen in:** the hand-linked diagnostic P4 `p4-lane-20261130/handlink/final4/rel/simple`.
  - It is P3a-built from frozen `be698e8279c`, with #13146, #13194 and #13235 backported as `@workaround`.
  - It was packaged by the Rust seed interpreter (diagnostic).
  - Exe sha256 `ca27041c…7f84`. `libsimple-compiler.so` sha256 starts `2b4cd6af9705`.
- **Follows:** `hir_interpreter_extern_rt_atomic_int_new_unbound_le_on_nil_2026-12-01.md`.
  - That `invalid operands for <=` failure is gone on this binary.
  - `run` of the merge reproducer prints `u=2`.

## What works

Run directly, from a git checkout (`simple-p4-rel-src-20261130`), the spec passes:

- `simple run tiny_spec.spl` exits rc=0.
- The output shows the `describe` title, then `it adds ... ok` and `it compares ... ok`.
- The spec is two `it` blocks: `1 + 1 == 2` and `2 <= 3`.

## What fails

| Command | Result |
|---|---|
| `simple test tiny_spec.spl` (daemon unavailable, "running directly [fallback]") | `FAIL (0 passed, 1 failed)`. Error: `no parseable pass/fail summary in test output; refusing synthetic pass`. |
| `simple test --no-session-daemon tiny_spec.spl`, run inside an 8 GiB cgroup | `TERMINATED: Memory limit exceeded (16GB) (unverified)`. Verdict: `outcome=NOT_RUN executed=0`. |

### Path 1 (fallback)

- The fallback ends in the no-summary branch of `test_executor_parsing.spl`. On release/1.0.0 that branch is at line 1072; in the frozen tree it is at line 987.
- That parser accepts only two summary forms:
  - per-`describe` `N examples, M failures` lines;
  - `SPEC FILE VERDICT`, which only the Rust seed's `report_spec_file_verdict` prints.
- The pure-Simple interpreter goes through `std.spec._execute_it`. That prints only the `it ... ok` / `it ... FAILED` suffixes, which `count_real_examples` (`test_runner_single.spl:762`) already recognises.
- So the fallback path cannot read any self-hosted interpreter run.
- Fix direction: have that branch use `count_real_examples` when there is no summary line.

### Path 2 (single-file)

- The process tree was inside an 8 GiB cgroup, so a real 16 GB overrun was impossible.
- The runner labels the verdict `(unverified)` itself.
- The memory-limit classification is therefore false. The child's real exit was not examined.

## Not yet done

- Root-cause path 2: find which exit status or signal the runner maps to "Memory limit exceeded".
- Re-test on a P4 built from a tree that carries the fix.

The evidence logs are in the lane directory, not in git: `final4/san/test.log`, `run_spec.log` and `test_single.log`.
