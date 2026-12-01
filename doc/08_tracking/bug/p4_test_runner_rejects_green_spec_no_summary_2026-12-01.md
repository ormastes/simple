# P4 `simple test` fails a green two-example spec: no parseable summary, or a false memory-limit kill

- **Date:** 2026-12-01
- **Status:** path 1 fixed and verified on P4 (2026-12-01, see "P4 re-test" below); path 2 re-diagnosed as a real OOM kill, label fixed.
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
- ~~The memory-limit classification is therefore false.~~ Superseded below: the kill was real.

#### Path 2 root cause (measured 2026-12-01)

The mapping:

- `run_scoped_child` (`src/lib/nogc_sync_mut/test_runner/native_owned_process.spl`) sets `limit_type = "memory"` in two cases:
  - `TerminationCause.MemoryMax`;
  - a failed budget decision whose reason contains `memory`.
- `TerminationCause.MemoryMax` comes from `_run_with_unix_limits` (`src/lib/nogc_sync_mut/io/resource_scope.spl`). That function runs the child in its own `systemd-run --user --scope`. The scope's supervisor reports `oom_kill:memory.peak:pids.events max`. `oom_kill > 0` maps to `MemoryMax`.
- `limit_exceeded_message` (`test_runner_execute.spl`) printed `options.max_mem_gb`, which is 16 by default.

What happened:

- That child scope is a sibling of the runner's cgroup, not a child of it. So it is clamped to the tightest ancestor `memory.max`: 8 GiB here, via `_ancestor_memory_max`.
- A capped re-run of the same command polled the child's scope: `run-r8ca1c1199…scope max=8589934592 peak=8589934592 events: max 65, oom 1, oom_kill 1`.
- The runner's own scope stayed at `oom_kill 0`, peaking at 8.27 GB.
- So the P4 child **really was OOM-killed at the 8 GiB clamped cap**, after about 40 s of the tiny spec. The classification was correct. Only the "(16GB)" label was wrong.
- On the fallback path the same child ran to completion: both `ok` rows, exit 0, 56 s. So under an 8 GiB clamp the P4 interpreter child runs out of memory on a two-example spec. That memory use is a separate P4 defect and is still open.

Fix: the verdict names the effective cap.

- `resource_scope_effective_memory_cap` computes it. `_run_with_unix_limits` also uses it, so the clamp is defined in one place.
- `memory_limit_label` builds the label, for example `8192MiB effective cap from an ancestor cgroup; 16GB requested`.
- Limit: the label is derived from `--max-mem` (`test_child_memory_bytes`). A call site that passes 0 and so falls back to the class default can still print the requested size rather than the cap it really got.

## Fix (path 1)

- `make_result_from_output` now counts std.spec's `it <name> ... ok` / `it <name> ... FAILED` rows (`count_spec_suffix_examples`, anchored), but only when the output has no summary-shaped line at all (`output_has_summary_line`).
- Fail-closed rules kept, each covered by a spec in `test/01_unit/app/test_runner_new/child_result_mapping_spec.spl`:
  - 0 counted rows still refuses a synthetic pass;
  - pending and skipped rows are never counted;
  - a pass row must start with `it ` and end with ` ... ok`, so prose and bare `✓` glyphs do not count;
  - a non-zero exit still fails the file;
  - truncated output still fails the file;
  - a marker-derived green with an error, crash or `Runtime error` line still fails the file;
  - a malformed `Results:` line, a zero-total `Results:` line, or an explicit `Passed: 0`/`Failed: 0` summary keeps its own verdict.
- `count_real_examples` moved from `test_runner_single.spl` into the lib, so the single-file runner and the lib share one implementation.
  - The single path keeps its historical unanchored `... ok` match: `count_spec_suffix_examples(output, false)`.
  - Only the no-summary lib fallback anchors the match.
- The real P4 child stream (`final4/san/run_spec.log`, 1,490 lines) through `make_result_from_output` gives `passed=2 failed=0 error=""`. Before the fix it was refused.
- Red to green, with the Rust seed interpreter `f43f68c218e` (diagnostic):
  - `child_result_mapping_spec` went from 35/37 to all green;
  - `args_parsing_spec` went from 25/27 to 27/27.

Residual: a self-hosted run that exits 0 after printing only some of its rows, with no error line, cannot be told apart from a complete run. The pure-Simple std.spec prints no terminal summary to check against.

## Not yet done

- ~~Re-test on a P4 built from a tree that carries the fix.~~ Done; see "P4 re-test".
- P4 interpreter child exceeds 8 GiB on a two-example spec (path 2 above).
  - **Measured 2026-12-01 on `final5`** (exe sha256 `ca27041c…7f84`), cwd a
    fresh `release/1.0.0` worktree at `0e501519059`, child bounded by
    `--max-mem=22` and the runner by a 24G scope with `MemorySwapMax=0`.
  - `tiny_spec`: green, `executed=2 passed=2`, runner max RSS 11.3 GB, 2:55.
  - Six orchestrator/container specs died in HIR before any example ran:
    `pipeline_runner_spec`, `oci_runtime_v1_spec`,
    `oci_restart_recover_live_spec`, `caret_native_loopback_spec`,
    `caret_controller_cli_acceptance_spec` (with `--no-cover-check`) and the
    cited `host_identity_v1_spec`. Each gave
    `TERMINATED: Memory limit exceeded (22GB)`, `outcome=NOT_RUN executed=0`,
    rc=5, in 3–5 min. `pipeline_runner_spec` also died at the default 16 GB.
  - The ceiling is unknown. Row detail:
    `doc/03_plan/agent_tasks/simple_orchestrator_status_20261126.md`, P4 section.
  - Every run, the green one included, also printed `test_db_lane_main: for
    loop over a non-iterable value`. That is side-lane noise and does not
    change the verdict.
- The interpreter child should print a terminal summary or verdict line. That would remove the residual above.
- `app/test_daemon/daemon.spl` (native session worker) calls `parse_test_output` directly with no marker fallback. That is not the interpreter path, and it is unchanged.

The evidence logs are in the lane directory, not in git: `final4/san/test.log`, `run_spec.log` and `test_single.log`.

## P4 re-test (2026-12-01)

- **Binary:** `final5`, which is `final4` with #13266 backported into the hand tree as `@workaround`.
  - Only the four library rows were recompiled: `resource_scope`, `test_executor_parsing`, `test_runner_execute`, `test_runner_metrics`.
  - `app.test_runner_new.test_runner_single` is not in the P4 row set. Its own hand compile still fails MIR with `unresolved method call: contains_key`.
- **Build and run:**
  - Packaged by the Rust seed interpreter, so this is diagnostic.
  - `libsimple-std.so` sha256 starts `cfb557b6bc8c`.
  - Run from a git checkout with `MemoryMax=24G`.

| Spec | Result |
|---|---|
| `tiny_spec.spl` (2 green examples) | rc=0, `outcome=OK declared>=2 executed=2 passed=2 failed=0` |
| `red_spec.spl` (1 green, 1 deliberately failing) | rc=1, `outcome=ERROR executed=2 passed=1 failed=1` |
