# P4 `simple test` fails a green two-example spec: no parseable summary, or a false memory-limit kill

- **Date:** 2026-12-01
- **Status:** path 1 fixed and verified on P4 (2026-12-01, see "P4 re-test" below); path 2 re-diagnosed as a real OOM kill, label fixed. The path 2 memory cause (TODO 510) was found and fixed in source on 2026-12-01: a quadratic MC/DC manifest build. **The manifest fix is verified on P4 `final6` (2026-12-01): the interpreter child of `test tiny_spec` peaks at 3.29 GB, down from 11.02 GB; the whole `test` tree is 6.37 GB, down from 11.05 GB.** TODO 510 stays open for the 6.3 GB test-db side lane and the 18 GB large-closure children; see "P4 re-test of TODO 510 (final6)". The side lane's 6.4 GB is measured as closure cost (287 modules), not MC/DC (on 6.43 GB / off 6.40 GB); see "TODO 510: the 6.3 GB test-db side lane". On 2026-12-03 the lane's compiler edge was traced and cut (seed: 334 → 216 `.spl` opened, 36 → 0 compiler, peak 555 → 427 MB, output byte-identical); see "TODO 510: the lane's compiler edge, traced and cut". P4 re-measurement is pending.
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
  - **Cause found; see "Path 2 memory: root cause" below.** Row detail:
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

## Path 2 memory: root cause (TODO 510, 2026-12-01)

**Binary and setup for every row below:** P4 `final5`.

- Exe sha256 `ca27041c…7f84`.
- cwd `simple-p4-rel-src-20261130`.
- Each run in its own `systemd-run --user --scope -p MemoryMax=… -p MemorySwapMax=0`.
- Peak RSS is from `/usr/bin/time`. During `test`, `/proc/<pid>/status` VmHWM was sampled every 3 s.

### Where the memory goes

| Run | Peak RSS | Wall |
|---|---|---|
| `run hello.spl` | 1.49 GB | 22.6 s |
| `run empty.spl` (rejected at entry) | 1.49 GB | 19.9 s |
| `run usespec.spl` (`use std.spec`, print) | 2.69 GB | 58 s |
| `run tiny_spec.spl` | 2.69 GB | 54 s |
| `test tiny_spec.spl --max-mem=22` | 11.05 GB | 182 s |
| `SIMPLE_MCDC_MODE=on run tiny_spec.spl` | 11.05 GB | 68 s |
| `SIMPLE_MCDC_MODE=on run hello.spl` | 1.49 GB | 19.6 s |
| `SIMPLE_MCDC_MODE=on run usespec.spl` | 11.05 GB | 58 s |
| same, `SIMPLE_MCDC_INCLUDE=no/such/dir` (4 manifest rows) | 2.86 GB | 50 s |
| same, include `nogc_sync_mut/io/`, `common/process/`, `nogc_sync_mut/spec` (4,072 rows, 558,590 B) | 5.14 GB | 58 s |
| same, full scope (7,986 rows, 1,019,892 B) | 11.05 GB | 58 s |

What the table shows:

- The 11 GB is in the interpreter **child**, not the runner. The child is `simple run <spec>`, sampled at 11.02 GB VmHWM. The runner parent peaked at 1.6 GB.
- The test-db side lane (`run src/app/test_runner_new/test_db_lane_main.spl`) was sampled at 6.3 GB while still running, so its peak is unknown. It inherits the same environment, so the same cause is **inferred**, not measured.
- The runner exports `SIMPLE_MCDC_MODE=on` (`test_runner_config.spl`). That alone turns a 2.7 GB `run` into 11 GB, at the same wall time.

### The cost tracks the manifest, quadratically

Extra RSS is measured over the 2.86 GB empty-scope baseline.

| Scope | Rows × final bytes | Extra RSS |
|---|---|---|
| Half | 4,072 × 558,590 = 2.27 GB | 2.28 GB |
| Full | 7,986 × 1,019,892 = 8.14 GB | 8.19 GB |

That is exactly two never-freed copies of the growing prefix per row.

### Cause

- `compiler_mcdc_obligation_manifest_sdn` (`src/compiler/10.frontend/core/ast_coverage_inventory.spl`) built the manifest with `out = out + row + "\n"`. `compiler_coverage_inventory_sdn` has the same shape.
- In native code every intermediate string stays resident.
- The manifest is built in phase 2, before HIR, for the whole entry closure. Larger closures therefore grow quadratically. This was measured for `pipeline_runner_spec` only (next section). For the other five orchestrator, OCI and caret specs that died above 22 GB, it is **inferred** from the same pattern.
- The underlying general defect is that native code does not free concat temporaries. It is recorded here and not chased further in this change.

### Orchestrator base without the manifest

`SIMPLE_MCDC_MODE=on SIMPLE_MCDC_INCLUDE=no/such/dir run test/02_integration/app/ci/pipeline_runner_spec.spl` gave:

- 6.19 GB peak, 122 s, with no OOM. This is the peak up to the error below, not the peak of a full run, which is still unknown.
- One example `ok`.
- Then a **separate** P4 interpreter defect stopped it: `unresolved method call: lower (receiver kind nil) at src/lib/nogc_sync_mut/fs/host_path.spl:46:16`. This is not fixed here.

### Fix

- Both builders now push their lines into a list and call `lines.join("\n")` once, with a trailing `""` so every line ends in LF.
- Native `join` lowers to `rt_string_join`, which is two passes and one allocation.
- The output is byte-identical. A new exact-bytes spec covers it: `flat_ast_child_ownership_spec.spl` "renders the coverage and MC/DC manifests byte-exactly, empty and populated". It was green before and after the change.
- `mcdc_coverage_gate_spec` is still green, 9/9.
- Both specs ran on the Rust seed `bin/local/simple`, sha256 `db800f2d8252…`. That is diagnostic.

### Red to green (native)

- An 8,000-row micro-repro with the same two builder shapes was built natively by Stage 2 `p3p3-lane-20261128/s2/simple` (sha256 `c7c151462a20…`, llvm).
- `concat` form: binary sha256 `6026a90f8090…`, 7.38 GB peak, 3.07 s.
- `join` form: binary sha256 `53f96d2c10ed…`, 9.5 MB peak, 0.03 s.
- Both printed `len=941790`.

### Not verified on P4 at the time (superseded: verified on `final6`, see the next section but one)

The fix has not run in a P4 binary. The hand pipeline (`p4-lane-20261130/hc_run_k1.sh`, `handlink/run_handpkg.sh`) is pinned to the read-only hand tree and its pooled cache rows, so it was not repeated on a copy.

Re-verify on the next P4 rebuilt from a tree that carries this change:

```sh
cd <git checkout> && systemd-run --user --scope -p MemoryMax=24G -p MemorySwapMax=0 \
  <p4>/simple test tiny_spec.spl --max-mem=22
```

The expected child peak is near 3 GB, not 11 GB. Then re-run the six orchestrator/container rows.

**Interim, diagnostic only:** narrowing `SIMPLE_MCDC_INCLUDE` bounds the manifest. It is not MC/DC-compliant evidence.

## P4 re-test of TODO 510 (final6, 2026-12-01)

**Binary:** P4 diagnostic `final6` (hand-packaged by the Rust seed interpreter;
backports #13146/#13194/#13235/#13266/#13323/#13333/#13339 as `@workaround`).
It is `final5` with four rows recompiled by P3a from the hand tree:
`ast_coverage_inventory` (#13323), `interpreter_control` and
`interpreter_run_abi` (#13333), and the library `test_executor_parsing`
(#13339). The app copy of `test_executor_parsing` has no row in any P4 build.

- Exe sha256 `ca27041c…7f84`, unchanged because the code is in `rel/lib`.
- `libsimple-compiler.so` `23b3e8bbe04a…` (final5 `912fea5194b2…`).
- `libsimple-std.so` `bcb6249da871…` (final5 `cfb557b6bc8c…`).
- Sanity: `run` of `var u = 0; val k = 2; u = u + k` prints `u=2`; `test`
  `tiny_spec` gives `outcome=OK executed=2 passed=2`; the deliberately red
  `red_spec` gives rc=1 `executed=2 passed=1 failed=1`.

**Method:** same as above. Command
`systemd-run --user --scope -p MemoryMax=24G -p MemorySwapMax=0 <final6>/simple test tiny_spec.spl --max-mem=22`,
peak from `/usr/bin/time`, plus `/proc/<pid>/status` VmHWM of every process
running the binary, sampled every 3 s with its command line.

| cwd | Runner tree max RSS (`time`) | Wall |
|---|---|---|
| `simple-p4-rel-src-20261130` (same as the 11.05 GB row) | 6.37 GB | 3:59 |
| fresh `release/1.0.0` worktree at `f538ac35fd5` | 6.43 GB | 7:49 |

Per process, fresh worktree:

| Process | VmHWM |
|---|---|
| interpreter child `run tiny_spec.spl` | **3.29 GB** (final5: 11.02 GB VmHWM) |
| runner `test tiny_spec.spl` | 2.00 GB |
| test-db side lane `run src/app/test_runner_new/test_db_lane_main.spl` | 6.34 GB |

Like-for-like check: `SIMPLE_MCDC_MODE=on run tiny_spec.spl` (cwd
`simple-p4-rel-src-20261130`) emits the full manifest, 7,986 rows and
1,019,892 B, the same as on `final5`. It peaks at **3.09 GB** in 58 s, against
11.05 GB on `final5`.

**Verdict: the manifest cause of TODO 510 is verified fixed.** The interpreter
child now peaks near 3 GB, as predicted. The row's literal check ("`test`
must peak near 3 GB") is not met: the `test` tree peaks at 6.37 GB, so TODO
510 stays open. The largest process in a `test` run is now the test-db side lane
(6.3 GB, the same lane earlier sampled at "6.3 GB while still running"). It
still ends with `for loop over a non-iterable value`, which does not change
the verdict.

What did **not** shrink: interpreter children with large closures. On the
same binary `caret_native_loopback_spec` and `host_identity_v1_spec` reached
18.5 GB and 18.1 GB before the runner's 900 s lane timeout. That is the
per-closure interpreter footprint ("the 2.7 GB `run` baseline" below), not the
MC/DC manifest. **Update 2026-12-03:** the two specs' closures are 838 and 818
modules (P4 `source_closure`), 4× `pipeline_runner`'s. The caret spec is cut to
172 modules, which gives 4.6 GB and 1:53. `host_identity_v1` waits on an owner
decision about `OrchestratorValidationReplyV1`. See
`orchestrator_spec_closure_18gb_2026-12-03.md`. Row detail:
`doc/03_plan/agent_tasks/simple_orchestrator_status_20261126.md`, P4 final6
section.

## TODO 510: the 6.3 GB test-db side lane (measured 2026-12-01)

**Binary:** a byte copy of P4 `final6` (exe sha256 `ca27041c…7f84`), run from a
fresh `release/1.0.0` worktree at `a415802821c` whose SCV cache was seeded
first. Command: `simple run src/app/test_runner_new/test_db_lane_main.spl`,
with no `--record`, under a 16 GB scope. Peak from `/usr/bin/time`.

| `SIMPLE_MCDC_MODE` | Peak RSS | Wall | End |
|---|---|---|---|
| unset | 6.40 GB | 1:43 | `for loop over a non-iterable value` |
| `on` | 6.43 GB | 1:38 | same |

- **MC/DC is not the cause.** On and off are within 0.5%. The manifest fix
  (#13323) already removed that share. Not exporting `SIMPLE_MCDC_MODE` to
  this lane would therefore save nothing.
- **The cost is the lane's closure.** It loads 604 source files, of which 287
  are in the compile closure (`[build] phase=source_closure … total=287`). The
  `tiny_spec` closure is 101 modules at 2.7 GB, so this is the same
  per-closure interpreter footprint as "the 2.7 GB `run` baseline" below, at
  about three times the module count.
- **What the closure holds** (measured from the 287 parsed paths in the run
  log): `nogc_sync_mut/test_runner` 33, `nogc_sync_mut/io` 29,
  `compiler/10.frontend/core` 21, `nogc_async_mut/test_runner` 19,
  `nogc_sync_mut/sffi` 16, `common/traceability` 15, `database` 24 (sync
  plus async), `common/crypto` 12, and others. 94 of the 287 are test-runner,
  database, doc-generator or traceability modules, which is what the lane was
  split out to hold.
- **21 compiler-frontend modules are also in the closure.** Which import
  pulls them in was not traced. If they are not needed, cutting that edge is
  the cheapest trim candidate.
- **No safe, small memory fix exists in the lane.** Trimming it means moving
  report generation or the DB writer out of process, which is a design change.
  The real lever is the per-module interpreter footprint, shared with every
  large-closure child (`caret_native_loopback` 18.5 GB and others).
- **The lane also never worked on P4, and that part is fixed.** It always
  ended in `for loop over a non-iterable value`, even after paying the
  6.4 GB. Cause: `cli_get_args` → `sys_get_args` had no interpreter arm and
  read as nil. Fixed on `work/p4-interp-orch-rows-20261201`: `sys_get_args`
  is bound to the same vector as `rt_get_args`. Seed red → green in
  `native_interpreter_gaps_spec`. It is not yet verified on P4, because that
  needs a rebuild.


## TODO 510: the lane's compiler edge, traced and cut (2026-12-03)

The "which import pulls in the frontend" question above is answered, and the
edge is cut in source.

**The chain.** The lane imported one function,
`update_test_database_from_record`, from `test_runner_helpers.spl`. Loading
that module loads all of its imports, and two of them reach the compiler:

- `test_runner_helpers` → `compiler.core.closure_analysis` and
  `compiler.core.call_graph` → `compiler.core.ast` → the AST, types and
  flat-pool modules. They are used only by the two `display_*_warnings`
  functions, which the lane never calls.
- `test_runner_helpers` → `test_runner_files` (for `strip_ansi`, used only by
  `parse_individual_results`) → `test_manifest_scanner` → `doctest_runner` →
  `doctest_child_execution` → `compiler.frontend.core.source_facts` → the
  lexer. From `doctest_runner` the same chain also reaches
  `test_executor_parsing` → `test_runner_mcdc_report` →
  `compiler.driver.driver_mcdc_report_gate` (`80.driver`) and
  `compiler.common` (`00.common` assurance and data schema).

**The cut.** `update_test_database_from_record` moved, unchanged, into a new
leaf module, `src/lib/nogc_sync_mut/test_runner/test_db_update.spl`. That
module imports only the test DB, the traceability codecs and
`ResourcePresence`. The lane imports the function from it.
`test_runner_helpers` re-exports the function with `export use`, so every
existing caller and facade is unchanged. The function had to become `pub fn`;
as a plain `fn` the seed rejected the cross-module import. One arm changed:
the push gate rejects `nil` outside `unsafe` in a new file, so the
missing-plan arm `case Ok(nil):` became `case Ok(_):`. It follows
`case Ok(Some(plan))`, so it catches both `None` and a flat nil and reports
"frozen execution plan is missing" either way. A seed probe returning `Ok(None)` takes the `Ok(nil)` arm in the old form and
the `Ok(_)` arm in the new one, so the result is the same. No lane run reached
that arm. A temporary spec also checked the `test_runner_helpers` re-export:
it called `update_test_database` (the wrapper, which now resolves the
recorder through `export use`), and the call returned `Ok` and wrote the DB.
Importing `update_test_database_from_record` through the three-hop
`gc_async_mut` facade also resolves. The pin is
`test/01_unit/lib/test_runner/test_db_lane_closure_spec.spl`: red on the base
(the module did not exist), 3/3 green after.

**Measured on the Rust seed.** Binary `bin/local/simple`, sha256
`a02ac5abb6f2b5db…`, at `release/1.0.0` `d368380e638`. The base ran in a
pristine worktree and the change in a sibling one. Each run used the same
two-file `--record`, under `MemoryMax=12G`, with the order alternated. The
module count comes from unique `.spl` files that `strace -e openat` saw opened.

| | `.spl` opened | compiler | frontend | Peak RSS (3 runs) | Wall |
|---|---|---|---|---|---|
| before | 334 | 36 | 24 | 555 / 564 / 568 MB | 1.49–1.97 s |
| after | 216 | 0 | 0 | 437 / 427 / 422 MB | 1.24–1.33 s |

- 118 files are no longer opened, and one is added (`test_db_update.spl`).
- The dropped files: 36 compiler files (22 `10.frontend/core`, 7
  `00.common`, 2 `80.driver`, plus package `__init__`s), 29 test-runner
  files (sync and async), 7 `nogc_async_mut/env`, 8 MC/DC files, and some
  crypto, hash and encoding modules.
- Seed opens and P4's `[build] phase=source_closure total=287` count
  different things: the seed also opens package `__init__`s. Intersecting the
  dropped files with the 287 paths of the P4 lane closure
  (`/home/yoon/dev/interp-orch-rows-ev/lane_closure.txt`) gives 106 of 287
  that are no longer imported. They include all 31 compiler modules (22 of
  them `10.frontend`), which leaves about 181. This is static: the 287 list is
  from `a415802821c`, not from a rebuilt P4.

**Same output.** The before and after runs were compared byte for byte after
four masks: the wall-clock `run_<micros>` ids, the WAL checkpoint
time/checksum field, the `test_db.xxh3_<hash>.csm` seal name, and the worktree
path in console text. With those masked, `test_db.sdn`, `test_db.sdn.wal`,
`test_result.md`, the directory listing, `git status` and console plus exit
code are identical on every path tried:

- the plain `--record` run (rc 0, 3 of 3 pairs);
- `--trace-record=<missing>` (rc 1, data persisted);
- `--trace-run=run_404` (rc 1, nothing persisted);
- a malformed `--prepare-request` and `--prepare-sspec-request` (rc 2).

The helper-consuming specs pass on both sides on the seed:
`warning_display_owner_spec`, `test_runner_warning_owner_spec`,
`test_db_record_spec`, and `test_db_write/passing_dir_exits_zero_spec`.

**SCV decode.** The P4 lane log shows six full inventory decode passes
(`[scv] decode progress=45000/48927` six times). That is the same six every
P4 `run` pays (see "the 2.7 GB `run` baseline" below and TODO 508), not
something the lane adds. The seed prints no `[scv]` lines, so the count
cannot be measured there.

**P4 effect is an estimate, not a measurement.** 6.4 GB / 287 modules is
about 22 MB per module including the fixed base. Dropping 106 of 287
modules would put the lane near 4–4.5 GB. That is still above the 3.29 GB
spec child, so the whole `test` run would still peak at the lane, at about
4–4.5 GB rather than 3 GB. Verifying it needs the coordinator's P4 rebuild.
The logs, scripts, sample record and drop lists are outside git in
`/home/yoon/dev/todo510-testdb-lane-evidence-20261203/`.
What remains in the lane is what it exists to hold: `nogc_sync_mut/io`, the
`database` sync and async modules, `common/traceability`, `doc_generator` and
`test_db_compat`. Reaching about 3 GB still needs the per-module interpreter
footprint fix (below) or the `io_runtime`/`process_ops` cycle cut.
TODO 510 stays open, owned by the per-closure footprint item below.

## Path 2 memory: the 2.7 GB `run` baseline (TODO 510, 2026-12-01)

This is the memory that remains with MC/DC off, after #13323. Measured on P4 `final5` (exe sha256 `ca27041c…7f84`), each run capped, peak RSS from `/usr/bin/time`. Warm repeats agree within 1%; the first run after the checkout or inventory changes reads about 200 MB higher.

| `run` of | Peak RSS | Wall |
|---|---|---|
| empty file / `print 1` | 1.48 GB | 21–30 s |
| `use std.io_runtime` (73 modules) | 2.37 GB | 71 s |
| `use std.spec` / `tiny_spec` (100–101 modules) | 2.68 GB | 56–63 s |

Two contributors, neither fixed yet:

1. **SCV source inventory decoded six times, about 1.3 GB.**
   - Every run decodes the same 18.6 MB, 48k-row inventory six times before compiling anything. The callers, named by gdb, are the binding check, apply-and-publish, the publish readback, source authority, snapshot entries and the admitted-digest reader.
   - Each pass costs about 300 MB in P4; gdb shows 88 → 387 MB inside the decode function alone.
   - The same decode built natively by Stage 2 (`s2/simple`, sha256 `c7c151462a20…`) peaks at 81 MB on release source and 87 MB on P4's own `be698e8`. So the per-pass cost comes from how P4 was built, not from the source.
   - Release has since removed the readback decode and memoizes most readers; the pass count on release has not been measured.
2. **Stdlib closure, about 1.2 GB.**
   - Parse is about 0.55 GB, surface building 0.3 GB and HIR 0.2 GB, for 1.19 MB of source.
   - `io_runtime` and `process_ops` (212 KB) are in one import cycle, so any `use std.io_runtime` costs about 0.87 GB.
   - Stubbing the `io_runtime → process_ops` edge left the closure unchanged (73/101 modules), because `sosix/host_facade` and other paths also reach `process_ops`.
   - Cutting the cycle is a multi-file stdlib change in the SOSIX area and needs an owner.

**Next steps:**
- Measure the decode pass count and per-pass cost on a P4 built from current release (TODO 508).
- Assign the `io_runtime`/`process_ops` cycle cut.

The repro programs (`d.spl`, `d2.spl`, `h.spl`) and the logs are kept outside git in `/home/yoon/dev/orch-p4-evidence-20261201/baseline-repro/`.
