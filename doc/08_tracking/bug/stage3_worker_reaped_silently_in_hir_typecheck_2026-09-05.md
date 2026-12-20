# Stage-3 worker dies silently in phase 3, and it is NOT an OOM
## Status: VERIFICATION_PENDING 2026-12-20 (wave-c3b; previously BLOCKED 2026-11-11 lane p3-comp9 / boot15 same
## day) — disposition re-verified: identical infra wall (needs a non-Windows aarch64
## host + sanctioned full-bootstrap Stage-3 run); boot15 grant intact, re-recorded
## below. Header flipped from "OPEN".

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** VERIFICATION_PENDING (P3) — 2026-12-20 wave-c3b: failing-worker SIGSEGV classification + post-HIR Dict census specs pass; awaiting >8 GiB full-closure Stage-3 self-host HIR replay
**READ `## UPDATE 2` FIRST.** The cause is a **SIGSEGV** in the Stage-2 compiler.
The title and the two sections below it record two earlier readings that are
both wrong (a kill, then an `exit(-1)`); they are kept only as history.
**Filed:** 2026-09-05
**Host:** aarch64-unknown-linux-gnu, 20 cores, 121 GB

## Symptom

```
warning: stage3 self-host worker was KILLED (reaped without a normal exit;
  the signal number was discarded by an older runtime ...); NOT a compile failure
error: --stop-after-stage3 requires a successful Stage 3 compiler
```

The worker dies between 1h and 1h45m of single-core work, always inside
`phase3:hir_typecheck`, and leaves **no diagnostic of any kind** — the saved
worker stderr ends mid-trace with zero `error`, zero `abort`, zero allocation
message.

## What has been ruled out, with evidence

| hypothesis | evidence against |
|---|---|
| compile error | 0 `HIR lowering error`, 0 `E-MIR-TYPE-ZeroKind`, 0 `post-mono-verify` in the worker stderr |
| worker timeout | budget is 6h (`DEFAULT_TIMEOUT_MS` raised 2026-09-04); deaths occur at ~1h-1h45m, and the live wrapper was confirmed as `timeout --kill-after=10s 21600s` |
| kernel OOM | no `Killed process` / `Out of memory: Kill` in `dmesg -T` |
| cgroup OOM | `/sys/fs/cgroup/<slice>/memory.events` reports **`oom_kill 0`**, and `memory.max` / `memory.high` are both `max` |
| host memory pressure | tree RSS 48-50 GB with 121 GB total; the run that died at 1h42m was EXCLUSIVE (116 GB free at start, nothing else building) |
| contention with a second build | reproduced with the machine to itself |
| the `bcmp`/libc stub defect | fixed and verified earlier; Stage 2 links `U bcmp` and its build reports only 1 compatibility alias |

## Why the signal number is still missing

`rt_process_wait`'s WNOHANG path already returns `-(128+signo)` on
`WIFSIGNALED`, and 2026-09-05 the same treatment was added to its blocking path
(`src/runtime/runtime_process.c`). The runtime archive that Stage 2 links was
rebuilt AFTER that edit (archive 05:33 vs source 05:12), so the fix is present —
yet the caller still sees the bare `-1` that renders as 255.

That leaves one reading: neither `WIFEXITED` nor `WIFSIGNALED` was true, i.e.
**`waitpid` itself failed** and returned < 0. The likely cause is `ECHILD` — the
child was already reaped by someone else. `process_run_timeout_live`
(`src/lib/nogc_sync_mut/io/process_ops.spl:284`) spawns through `setsid` and
polls with its own budget, so a second reaper in that path would produce exactly
this: a process that is gone, a wait that fails, and no signal to report.

## Next steps, in order

1. Instrument `rt_process_wait`'s `waitpid(...) < 0` branch to report `errno`
   (distinguish `ECHILD` from `EINTR`). This is the cheapest possible probe and
   settles whether the child is being double-reaped rather than signalled. Note
   `check-process-wait-eintr-retry` already exists as an advisory push gate —
   the EINTR path has a history here.
2. If `ECHILD`: find the second reaper on the `process_run_timeout_live` path.
   The worker may in fact have exited normally, with its status lost — in which
   case Stage 3 may be much closer to green than the "KILLED" wording suggests.
3. Only if that is excluded, treat it as a genuine crash in the Stage-2
   compiler during `hir_typecheck` and bisect by module.

## Context

This is the last blocker on a Stage-3 self-host for this host. Everything ahead
of it is fixed and verified: the `Optional<aggregate>` codegen defect that
caused `E-MIR-TYPE-ZeroKind` (3 raises -> 0), the 57 fabricated libc stubs
including `bcmp`, and the HIR import-resolution failure in
`driver_compile_vhdl_expr.spl`. Phase 3 now completes on some runs and the build
has reached `phase4:monomorphize:done` and `aot:lower_to_mir:start`.

## UPDATE: waitpid did NOT fail — 255 is the worker's own exit(-1)

The errno probe added to `rt_process_wait`'s `waitpid(...) < 0` branch
(`diag(runtime): say why waitpid failed instead of collapsing it to -1`) printed
**nothing** across a full Stage-3 run that ended in the same "KILLED" message.
So that branch was never taken: `waitpid` succeeded.

That eliminates the ECHILD / double-reap theory from the section above, and with
`WIFEXITED` false ruled out too (the caller would have seen the real code), the
remaining reading is the one the older record already named:

> 255 ... is the conventional shell rendering of an exit(-1)
> — `doc/08_tracking/bug/bootstrap_exit_255_misreported_as_signal_127_2026-09-02.md`

**The worker is not being killed at all. It is exiting -1 on one of its own
error paths, silently, during `phase3:hir_typecheck`.** The bootstrap's
"was KILLED (reaped without a normal exit)" wording is therefore actively
misleading here and has now cost three separate investigations — an OOM hunt, a
rogue-killer hunt, and a double-reap hunt — all excluded by measurement.

### Corrected next steps

1. Fix the classification in `bootstrap-from-scratch.sh` (~:2937): a 255 must not
   be reported as "KILLED ... signal number discarded". Per the 2026-09-02
   record it is an `exit(-1)`. The runtime now reports genuine signal deaths as
   `-(128+signo)`, so that arm can say so plainly.
2. Find the worker's `exit(-1)` / `return -1` path that runs during HIR
   typecheck and give it a message. It currently produces no stderr whatsoever —
   the saved worker log ends mid-trace with zero `error` lines.
3. Only then resume bisecting the Stage-3 build itself.

Everything ahead of this in the pipeline is fixed and verified; see the Context
section above.

## UPDATE 2 (2026-09-05, afternoon): it is a SIGSEGV. Both earlier readings were wrong.

The evidence was already on disk when UPDATE 1 was written, in two places
nobody had looked:

```
build/bootstrap/logs/aarch64-unknown-linux-gnu/stage3-native-build.log:23649
    timeout: the monitored command dumped core

/var/log/apport.log
    2026-09-05 08:04:07,490: called for global pid 1387485, signal 11, core limit 0, dump mode 1
    executable: .../stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple
      (command line ".../stage2-admitted/simple run src/app/cli/native_build_worker.spl
       --target aarch64-unknown-linux-gnu --backend llvm --runtime-bundle core-c-bootstrap
       --threads 2 ... -o .../simple src/app/cli/bootstrap_main.spl")
    executable does not belong to a package, ignoring
```

**Signal 11 = SIGSEGV, in the Stage-2 compiler, running the Stage-3
native-build worker.** It is not an OOM, not an external kill, not a double
reap, and not an `exit(-1)` on one of the worker's own error paths. UPDATE 1's
retraction of the signal reading is itself retracted; the 2026-09-03
"CORRECTED" note in the bootstrap's 255 arm was closer to the truth than what
replaced it.

### Why four investigations missed a line that was sitting in the log

1. `timeout`'s `dumped core` line was not in `native_build_line_is_diagnostic`,
   so `eprint_bounded` dropped it with the other 9,929,264 of 9,941,264 stderr
   bytes it drops **from the middle**. It survived here only because the crash
   happened close enough to the end to land in the preserved tail.
2. The 255 never meant "killed". It is `native_build_main.spl` returning its own
   `-1` from `process_run_timeout_live`. **Which `-1`, and from which of the two
   `rt_process_wait` twins, is NOT yet established** — and the fix below does
   not depend on the answer, because it keys on the `dumped core` string rather
   than on the number.
   What is known: `runtime_process.c` reports `-(128+signo)` on `WIFSIGNALED`
   since 2026-09-05, while both **Rust** twins still end
   `status.code().unwrap_or(-1)`
   (`src/compiler_rust/runtime/src/value/sffi/env_process.rs:1002,1021`,
   `compiler/src/interpreter_extern/system.rs:1226,1241`) and `ExitStatus::code()`
   is `None` for a signal death — so WTERMSIG is discarded there exactly as it
   used to be in C. That is a real gap either way.
   What does NOT add up, and is left open rather than papered over: the polled
   pid is the outer `/bin/sh` that execs `setsid -w`, and `setsid -w` exits
   *normally* with `128+signo` when its child dies by a signal, so a correct
   wait should have returned **139**, not `-1` and not `None`. Candidates still
   to check: `setsid` exec'ing in place instead of forking (so the polled pid is
   itself the SIGSEGV victim), or the Rust twins' "pid not found in
   SPAWNED_CHILDREN" arm, which also returns a bare `-1`. The errno probe added
   to the C function printing nothing is consistent with the C function never
   running, but does not prove it.

### Fixed in this change (diagnostics only — the SEGV itself is still open)

- `native_build_line_is_diagnostic` now keeps `dumped core` / `core dumped`, so
  the line can never again be truncated away.
- `native_build_main.spl` classifies a `-1` whose stderr carries `dumped core`
  as **CRASHED**, and prints the apport/gdb recipe for a backtrace.
- The bootstrap's 255 arm no longer asserts a kill; it says the wrapper lost the
  status and points at the log that carries the real classification.

### Core dumps now get saved on this host

apport was receiving the core and discarding it (`executable does not belong to
a package, ignoring`). Fixed without root:

```sh
printf '[main]\nunpackaged=true\n' > ~/.config/apport/settings
```

Verified with a deliberate SIGSEGV: apport wrote `/var/crash/<path>.crash` plus
a core under `/var/lib/apport/coredump`. `core_pattern` is a pipe, so
`RLIMIT_CORE=0` does not suppress it. The next Stage-3 run therefore yields a
backtrace:

```sh
apport-unpack /var/crash/<report>.crash /tmp/u
gdb <stage2-admitted/simple> /tmp/u/CoreDump -batch -ex bt
```

### Remaining next steps

1. Re-run Stage 3 and take the backtrace. **This supersedes the module bisect**
   in the previous section — do not bisect before reading the trace.
2. ~~Port the signal fix to the Rust twins~~ **DONE 2026-09-05.** A
   `wait_status_to_code` helper in each of
   `runtime/src/value/sffi/env_process.rs` and
   `compiler/src/interpreter_extern/system.rs` replaces the four
   `status.code().unwrap_or(-1)` sites in the two `rt_process_wait`
   implementations, matching `runtime_process.c`. Scoped deliberately: the seed
   has 28 `code().unwrap_or(-1)` sites and only those four are
   `rt_process_wait`; `native_command_run`, `rt_process_execute` and the linker
   invocations keep their existing contract.
   The caller-side hazard this note predicted was real and is fixed in the same
   change: `native_build_normalize_exit_code` (extracted from the inline test on
   `4294967295` alone) now restores the sign across the whole zero-extended
   range, so `-139` reads as `-139` rather than `4294967157`, and a new
   `code < -128` arm names the signal — SIGSEGV/SIGABRT points at the core,
   SIGKILL/SIGTERM at an OOM reaper.
   `cargo check --release --bin simple` clean (0 errors); spec 11/11.
   **Not in the run starting now:** without `--full-bootstrap` the bootstrap
   never runs cargo and reuses the existing seed, and rebuilding
   `target/bootstrap/simple` mid-flight would swap the binary out from under a
   concurrent session. The Rust half takes effect on the next full bootstrap;
   the pending run's value is the backtrace, which does not depend on it.
3. Lead, not a hypothesis: the last file before the crash,
   `src/compiler/driver/pipeline_fn.spl`, chased the builtins `Option` / `text`
   / `i64` as re-exports through `compiler.common._Attributes.decl_attrs` and
   registered nothing. A nil-aggregate deref in native code is the same class as
   the `E-MIR-TYPE-ZeroKind` defect fixed on 2026-09-03. The worker also runs
   `--threads 2`, and the death point varies (1h–1h45m), which fits a race or a
   use-after-free better than deterministic recursion. `--threads 1` is the
   one-run discriminator if the backtrace proves unobtainable.

### Two collateral defects found while fixing the diagnostic (both fixed here)

1. **The streaming diagnostic collector had been clobbered by a merge.**
   `5975608cddc perf(native-build): stream sparse diagnostics` replaced the
   `for line in output.split("\n")` collector — which materialises the whole
   9.9 MB stream as an array of lines — with a `native_build_range_contains`
   scanner that never allocates. `e274cd33719 chore: merge all share-history
   worktree branches into main` reverted the implementation and kept the test.
   Restored, with the two new needles folded in. This is the sync-clobber
   pattern `.claude/rules/vcs.md` § "Sync must never clobber" describes.
   Bounded, so the restore is known to be complete: comparing the top-level
   function sets of the file at `5975608cddc` and at `HEAD`, the ONLY names
   present then and missing now were `native_build_range_contains` and
   `native_build_range_is_diagnostic` (`run_native_build_worker` merely gained
   `pub`). Nothing else in this file was reverted.
2. **The test that should have caught (1) had never run.** It ends
   `expect(src).not_to_contain(...)`, and `not_to_contain` is not a matcher this
   spec runtime has — `src/lib/nogc_sync_mut/spec.spl` offers `to_contain` plus
   an `ExpectScalarMatcher.not_()` that is implemented for `i64` only (and used
   by zero tests). So the example ERRORED on every run with `method
   not_to_contain not found on type str` and the guard was decorative. Rewritten
   as `expect(src.contains(...)).to_be_false()`.
   Open feature request, not fixed here: a `not_()` (or `not_to_*`) negation
   usable on `text`, and a spec-runtime rule that an unknown matcher is a hard
   error at the file level rather than one silently red example among ten.

`test/01_unit/app/cli/native_build_bootstrap_lane_contract_spec.spl` is now
10/10 green, up from 9/10 with the guard permanently broken.

## UPDATE 3 (2026-09-05, midday): the SEGV is in the post-loop window, not in a module

The crash point is now bounded to a few lines, from the stage3 log alone
(`build/bootstrap/logs/aarch64-unknown-linux-gnu/stage3-native-build.log`,
whose preserved tail carries the worker's last stdout lines):

```
[BOOTSTRAP-PHASE] +3766176ms phase3:hir:file:done src/compiler/driver/pipeline_fn.spl module=compiler.driver.pipeline_fn funcs=-1
[build] hir 771/771 step 2/6 +3766176ms dt=446ms compiler.driver.pipeline_fn
timeout: the monitored command dumped core
```

**`771/771`: the per-module HIR loop finished.** `pipeline_fn.spl` was the last
module, not a culprit — the "lead" in UPDATE 2 about its re-export chase is
withdrawn. The first marker the streaming path emits after its loop is
`phase3:streaming_source_reclaim:done` (`driver_hir_pipeline_lowering.spl`,
`lower_and_check_streaming_surfaces_impl`), and it never appeared, so the fault
lies in the code between the two — a window that until this change had NO
marker of its own:

1. `hir_cache_summary()` (only if the HIR cache is enabled; it is not here),
2. the `self.ctx.hir_modules / hir_module_count_value / bootstrap_entry_hir`
   publish,
3. `driver_validate_value_struct_layouts` — five full-closure sub-passes:
   `validate_value_struct_layouts` (array view), then `validate_layer_eq_types`,
   `validate_effect_contracts`, `validate_aspect_contracts` and
   `weave_forward_advice`, all four of which index `Dict<text, HirModule>`,
4. `ast_reset()`, `self.ctx.modules = {}`, `lexer_release_parse_source_globals()`,
5. `reclaim_source_contents()` / `reclaim_streaming_source_contents_owner()`.

Path identification: the lane exports `SIMPLE_STAGE3_STREAMING_SURFACES=1`
(`bootstrap-from-scratch.sh:2496,2837`), which is the streaming gate in
`driver_phase_gates.spl:50`; and every `file:done` line says `funcs=-1`, which
is the streaming loop's `hir_module.functions.len()` — the non-streaming loop
prints `keys().len()`, which cannot be -1.

### Proven vs inferred

Proven: SIGSEGV (four apport `signal 11` entries for the stage2 binary);
loop complete at 771/771; crash before `streaming_source_reclaim:done`;
**`Dict.len()` returns -1 in the seed-compiled Stage-2 binary on aarch64** —
reproduced with a one-module probe through the same worker (`funcs=-1` for a
module with one function; the legacy path prints `funcs=1` for the same file).
The window runs to completion for a one-module closure (probe reached
`phase4:monomorphize:done`), so whatever faults is closure-size dependent.

Inferred (not yet observed): the fault is one of the four Dict-reading passes
in step 3 dereferencing a `Dict<text, HirModule>` value that native bootstrap
dropped under full-closure pressure. That failure mode is already documented in
the tree — `validate_value_struct_layouts` was moved to an aligned array view
for exactly this reason ("native bootstrap can retain a dictionary key while
dropping its aggregate HIR value", `35.semantics/value_struct_layout.spl`), and
`lower_and_check_impl` carries the same warning about reading the bootstrap
entry back through the Dict. The other four consumers were never converted.

### Changed (working tree, uncommitted)

- `driver_hir_pipeline_lowering.spl`: `log_phase` receipts after the loop
  (`hir:loop:done`), after the ctx publish (`hir:ctx_publish:done`), around
  validation (`hir:validate:start/done`), after `ast_reset`
  (`hir:ast_reset:done`), after the lexer release (`hir:lexer_release:done`)
  and between the two reclaims, on BOTH the streaming and the legacy path. All
  gated by the existing `SIMPLE_COMPILER_PHASE_PROFILE=1`, which the lane sets.
  The streaming `file:done` now prints `driver_dict_entry_count(...)` instead
  of the broken `.len()`.
- `driver_hir_pipeline_support.spl`: a receipt around each of the five
  sub-passes, plus a fail-closed census before the first Dict-reading pass:
  every `hir_modules[key]` is tested with `rt_heap_ref_wellformed` (the C
  function is a bit test; the `val module_value: HirModule = hir_modules[key]`
  binding before it may itself copy the aggregate under native value
  semantics, which is why the census is bracketed by its own
  `dict_census:start/done` receipts); any dropped value is named on stderr
  UNCONDITIONALLY (`[post-hir-validation-fatal] ... dropped HIR aggregate:
  <module>`), an error is recorded, and the four Dict passes are skipped. If
  the predicate rejects EVERY module it is treated as unreliable for this
  value representation (`HirModule` is a `struct`; every existing
  `rt_heap_ref_wellformed` caller passes a class or an array), a one-line
  notice is printed and the validators run unguarded as before — the census
  cannot turn a healthy build into a failure. If the hypothesis is right the
  next Stage 3 fails loudly with module names instead of dumping core; if it
  is wrong, the receipts name the step that does.

The driver is compiled INTO Stage 2 (a marker added to source did not appear
when the current stage2 binary ran the worker), so these edits take effect on
the next Stage-2 rebuild, which the bootstrap performs anyway. Caveat: the
binary that crashed (`stage2-admitted`) is gone and Stage 2 was rebuilt at
08:06 with 2 modules recompiled, so the next run is not guaranteed to fault
identically.

### Probe recipe (seconds, does not disturb a running build)

```sh
cd /home/yoon/dev/simple
SIMPLE_STAGE3_STREAMING_SURFACES=1 SIMPLE_NATIVE_BUILD_WORKER=1 \
SIMPLE_EXECUTION_MODE=interpret SIMPLE_BOOTSTRAP=1 SIMPLE_CACHE_SCOPE=segv-probe \
SIMPLE_COMPILER_PHASE_PROFILE=1 \
SIMPLE_RUNTIME_PATH=$PWD/build/bootstrap/stage3/aarch64-unknown-linux-gnu/stage2-runtime-authority \
build/bootstrap/stage2/aarch64-unknown-linux-gnu/simple run src/app/cli/native_build_worker.spl \
  --source $PWD/src/app/cli --source $PWD/src/lib --entry-closure \
  --entry /tmp/probe.spl -o /tmp/probe.out 2> /tmp/probe.stderr
grep -o 'phase3:[a-z_:]*' /tmp/probe.stderr | sort -u
```

Invoking the worker directly (not `native-build`) is what makes the driver's
stderr visible: the orchestrator relays it only on failure. The link step of
this direct form fails in this shell environment (`collect2`), which is after
phase 4 and irrelevant to the window.

## UPDATE 4 (2026-09-05): `gdb bt` will NOT symbolize this class of crash

(Renumbered from a second "UPDATE 3" — a parallel session added the post-loop-window
UPDATE 3 above concurrently and both landed with the same number.)

The apport route was dry-run against a real, unrelated compiler SIGSEGV that
landed while waiting for the box: `bin/simple fmt <file>` (another session,
11:41:33). apport-unpack and gdb both work end to end — a 1.16 GB core came out
cleanly — but the backtrace is worthless:

```
#0  0x000004b4e03dbb24 in ?? ()
#1  0x000004b4c3fbc1e1 in ?? ()
Backtrace stopped: previous frame inner to this frame (corrupt stack?)
```

Both addresses resolved, via the report's own `ProcMaps` **as read at the time**,
into `rw-p ... [anon:mimalloc]` — the heap, with no execute permission — and the
core carried **zero** non-file-backed executable mappings, so this was not
unsymbolized JIT code. The process branched to a data address:

```
pc  0x4b4e03dbb24   memory at pc: 0000000000000000 0000000000000000
lr  0x4b4d85062a4   (also inside the mimalloc heap)
x0  0x4b4d7ff7781   x8 same — note the low bit set
```

An indirect call went through a value that was not a code pointer, and landed in
zeroed heap. `x0`/`x8` being odd is the signature of a **tagged** Simple value
used as a raw pointer.

### What this changes

1. **Do not plan on `gdb -batch -ex bt`.** The stack is unwindable only until the
   first bogus frame, and the PC has no symbol because it is not in any text
   segment. The recipe printed by `native_build_main.spl` has been updated
   accordingly.
2. **The core is still worth taking** — just read different things from it:

   ```sh
   apport-unpack /var/crash/<report>.crash /tmp/u
   gdb <binary> /tmp/u/CoreDump -batch \
       -ex 'info registers pc lr sp x0 x1 x8 x29 x30' -ex 'x/4xg $pc'
   awk '{split($1,a,"-"); lo=strtonum("0x" a[1]); hi=strtonum("0x" a[2]);
         if (PC>=lo && PC<hi) print}' PC=<pc> /tmp/u/ProcMaps
   ```

   If the Stage-3 crash shows the same signature — PC inside a `rw-p` mimalloc
   mapping, memory at PC all zeroes, `x0` an odd tagged value — it is the same
   root cause as this one, and no symbolized trace is needed to say so.
3. **CAVEAT added on re-check — this core no longer exists, and the "strong
   lead" below is weaker than first written.** apport names a report by
   EXECUTABLE PATH, so a second crash of the same binary **overwrites** the
   first. Three minutes later `bin/simple fmt m_nosep.spl` crashed again and
   replaced the report; the surviving one is a SIGABRT through
   `std::process::abort` (fully symbolized Rust frames), a different failure
   entirely. The SIGSEGV registers and mapping above were read from the original
   core and are recorded faithfully, but they can no longer be re-derived.
   Mitigation now running: `build/segv-repro/crash/` snapshots every report by
   content hash the moment its mtime changes, so the Stage-3 core cannot be lost
   the same way.
   **And the producer does not match.** The crashing binary was
   `bin/release/aarch64-unknown-linux-gnu/simple`, which self-identifies as the
   **Rust seed** ("this Rust-built Simple binary is a bootstrap seed only";
   123 rustc/cargo path strings). No code emitted by Stage-2 runs in that
   process, so the fmt SIGSEGV **cannot** be an instance of the Stage-2 codegen
   defects, however similar the shape.
4. **The lead survives for Stage 3, on a different footing:** that signature is exactly what
   `f0963796462 docs(bug): five silent wrong-value defects in Stage-2 aarch64
   codegen` describes — a value arriving with the wrong representation. A
   miscompiled tagged value used as a call target produces precisely this crash.
   Unlike the fmt binary, the Stage-3 victim IS a Simple-compiled compiler
   (`stage2-admitted/simple`), so a codegen defect in whatever produced it can
   reach it. Defect 1 there (a `fn(...)` parameter called indirectly returns
   garbage — an unstable value, "consistent with a live pointer truncated to 32
   bits") and defect 3 (calling a closure SEGVs outright) are the same mechanism
   as a branch to a non-code address, and `phase3:hir_typecheck` is exactly the
   kind of code that calls through function values. Sharp prediction to test:
   if the Stage-3 core's PC is likewise a non-executable data address reached
   via an indirect call, the two records are one defect.
   Confirm by comparing signatures once the Stage-3 core exists; do not merge the
   two records before that.

## CONFOUND: some "KILLED" runs were cross-session `pkill`, not the defect

A second Claude session working in the same clone reported that its Stage-3
worker was SIGTERM'd five times, each ~428s in during `phase2:parse`. It traced
the sender with `strace -f -e trace=kill,tgkill`: SIGTERM, `si_code=SI_USER`,
from a pid outside its own process tree.

That was this session. While cycling Stage-3 attempts I used unanchored
patterns — `pkill -9 -f native_build_worker` and
`pkill -9 -f bootstrap-from-scratch` among them — which match ANY worker under
this clone, not just my own.

**Consequence for this record.** "Worker was KILLED (reaped without a normal
exit)" is therefore ambiguous across today's runs and must be split by signal
before being treated as evidence:

- **SIGTERM (15), `si_code=SI_USER`** — an external `pkill`. Not the defect.
  These clustered early, around `phase2:parse`.
- **SIGSEGV (11)** — the real defect. Four `signal 11` entries for
  `stage2-admitted/simple` appear in `/var/log/apport.log` today, and the
  stage3 log tail ends `timeout: the monitored command dumped core`. These land
  much later, after `hir 771/771`, in the window named in UPDATE 3.

Any run whose only evidence is the bootstrap's "KILLED" wording, with no apport
`signal 11` entry and no core dump, should be discarded rather than counted.
The crash window in UPDATE 3 rests on the log tail (`hir 771/771` reached,
`phase3:streaming_source_reclaim:done` absent) and on apport, so it stands.

**Practice going forward:** kill by PID, or anchor the pattern on the tree you
own (e.g. `pkill -f '/home/yoon/dev/simple-bs/.*native_build_worker'`). This
clone is shared by concurrent sessions; a bare command name is not a safe
selector. The same sharpness cost the other session its own shell earlier today.

## ROOT CAUSE of the "KILLED" population: an RSS monitor with a 24 GB ceiling

`scripts/resource/kill_simple_monitor.shs` runs on this box and kills any
`bin/simple run|test` process whose RSS exceeds **24,000 MB**
(`KILL_SIMPLE_MEM_MB`). Its own log, `/tmp/kill_simple_monitor.log`, names the
victims:

```
2026-09-05T14:09:42 KILL pid=1912942 reason=simple_rss measured=24455 limit=24000
2026-09-05T14:21:35 KILL pid=1930788 reason=simple_rss measured=24254 limit=24000
2026-09-05T14:33:18 KILL pid=1948655 reason=simple_rss measured=24766 limit=24000
2026-09-05T14:45:11 KILL pid=1975993 reason=simple_rss measured=24749 limit=24000
2026-09-05T14:54:04 KILL pid=1978668 reason=simple_rss measured=24112 limit=24000
2026-09-05T15:02:26 KILL pid=1980660 reason=simple_rss measured=24071 limit=24000
2026-09-05T15:11:49 KILL pid=1983604 reason=simple_rss measured=24118 limit=24000
2026-09-05T16:37:30 KILL pid=2011613 reason=simple_rss measured=42655 limit=24000
```

22 kills in one day, all `reason=simple_rss`, all at the limit. Kills recur every
~10-12 minutes, matching a Stage-3 worker crossing 24 GB roughly 7 minutes in.

**A Stage-3 self-host cannot complete on this host while that monitor runs.**
Workers legitimately reach 42-50 GB; the ceiling is 24 GB, so the run is killed
long before the compiler can fail or succeed on its own terms.

The monitor explicitly protects `simple_mcp_server`, `simple_lsp_mcp_server`,
`tmux`, `claude`, `codex`, `node` and `npm`. Bootstrap workers are not on that
list. That looks like an oversight rather than intent: a self-host worker is
precisely the "large but legitimate" case the RSS guard is not meant to catch —
its stated target is the no-GC balloon class that OOM-crashed the host
(`simple_runaway_oom_host_crash_2026-06-14`).

### What this invalidates

Every run in this record whose only evidence is "worker was KILLED (reaped
without a normal exit)" must be re-filtered before being counted as the SIGSEGV:

- **SIGTERM, si_pid tracing to the monitor** — the RSS ceiling. Not the defect.
- **SIGSEGV (signal 11 in /var/log/apport.log, plus a core dump)** — the defect.

The apport signal-11 entries remain real and remain separate, so the crash
window identified from the log tail (`hir 771/771` reached,
`phase3:streaming_source_reclaim:done` absent) still stands. But the *population*
of runs attributed to it was inflated by monitor kills.

### Also retracted

An earlier section of this record blamed a concurrent session's unanchored
`pkill -f` for a peer's five killed runs, and that session accepted the blame.
The monitor log refutes it for at least the first reported victim: pid 1983604
was killed at 15:11:49 by the monitor, `reason=simple_rss measured=24118`. The
unanchored `pkill` was a genuine practice error and the anchoring rule stands,
but it is not the explanation for those deaths.

### Fix options (owner decision)

- Run the bootstrap with `KILL_SIMPLE_MEM_MB=65536` in its environment, or
- add the `native_build_worker` argv to the monitor's protected list.

Not changed here: the monitor is a shared resource guard and another session had
a live run against it at the time of writing.


## Addendum 2026-11-11 — P3 boot15 lane triage (worktree simple-p3-boot15-20261111, base f7640d20a458)

**Verdict: BLOCKED — kept OPEN.** The SEGV itself remains the sole open defect; this
lane confirms the diagnostics from UPDATE 2/UPDATE 3 are now IN TREE, so the next run
names its own crash window:

- Commit `3adea6ecb4c1` ("diag(driver): name the Stage-3 crash window, and census Dict
  modules fail-closed") is an ancestor of this base. Verified present in source:
  `phase3:hir:loop:done` / `phase3:hir:ctx_publish:done`
  (`driver_hir_pipeline_lowering.spl:1551,1596,2442,2530`), the fail-closed Dict census
  `phase3:hir:validate:dict_census:start/done` plus `[post-hir-validation-fatal]`
  naming dropped HIR aggregates (`driver_hir_pipeline_support.spl:641-644`), and
  `driver_dict_entry_count` (`driver_hir_pipeline_support.spl:257`) replacing the
  broken `Dict.len()` on the streaming `file:done` line.
- The environment confounds this record isolated (RSS monitor `KILL_SIMPLE_MEM_MB`
  24 GB ceiling at `scripts/resource/kill_simple_monitor.shs:47` still kills
  legitimate 42-50 GB workers; unanchored `pkill` practice note stands) are documented
  and unchanged; both are owner decisions recorded in the body.

**Grant (non-Windows host, aarch64-unknown-linux-gnu):**
`KILL_SIMPLE_MEM_MB=65536 sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage3`
with `SIMPLE_STAGE3_STREAMING_SURFACES=1 SIMPLE_COMPILER_PHASE_PROFILE=1` and apport
core capture armed (`printf '[main]\nunpackaged=true\n' > ~/.config/apport/settings`;
snapshot `/var/crash` by content hash — apport overwrites same-executable reports).
Read the core by registers/ProcMaps per UPDATE 4 (`gdb -batch -ex bt` will NOT
symbolize this class). The in-tree receipts now bound the fault to
loop-done / ctx_publish / validate:census / ast_reset / lexer_release / reclaim; the
`[post-hir-validation-fatal]` line names any dropped module outright. Do not bisect by
module before reading that trace — UPDATE 3 supersedes the bisect.

## Addendum 2026-11-11 — P3 comp9 lane triage (worktree simple-p3-comp9-20261111, base 77be2266752d)

**Verdict: BLOCKED — confirms boot15 same-day triage; not re-litigated.** Grant integrity
re-verified at this base:

- diag commit 3adea6ecb4c1 IS an ancestor of base 77be2266752d; the crash-window receipts
  are present: `phase3:hir:validate:dict_census:start/done dropped=... total=...` at
  `src/compiler/80.driver/driver_hir_pipeline_support.spl:641-644` (exactly the lines
  boot15 cited), the fail-closed `[post-hir-validation-fatal]` dropped-aggregate naming at
  `src/compiler/80.driver/cache/driver_hir_post_validation_gate_facts_v1.spl:64-89`, and
  the loop/ctx_publish receipts in `driver_hir_pipeline_lowering.spl` (4 hits for
  `hir:loop:done`/`hir:ctx_publish:done`).
- Same infra wall: the SEGV repro requires the sanctioned
  `--full-bootstrap --stop-after-stage3` run on an aarch64-unknown-linux-gnu host with
  apport core capture and the RSS ceiling lifted — the lane host is Windows
  (llvm-mingw) with no aarch64 guest, and entry-closure native builds are forbidden
  in-lane, so no seed-smoke or source-only settlement is possible.
- No absorber: `git log --all --grep stage3_worker_reaped` finds only the boot15 doc
  commit b15f4a2093af and the runtime signal-diagnostic fixes (4469ab6a154b,
  d44c31c8cbac) that landed the UPDATE-2 diagnostics — none claims the SEGV itself.

Verbatim grant (from boot15 addendum, re-recorded intact, non-Windows
aarch64-unknown-linux-gnu host):
`KILL_SIMPLE_MEM_MB=65536 sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage3`
with `SIMPLE_STAGE3_STREAMING_SURFACES=1 SIMPLE_COMPILER_PHASE_PROFILE=1` and apport
core capture armed (`printf '[main]\nunpackaged=true\n' > ~/.config/apport/settings`;
snapshot `/var/crash` by content hash — apport overwrites same-executable reports).
Read the core by registers/ProcMaps per UPDATE 4 (`gdb -batch -ex bt` will NOT
symbolize this class). The in-tree receipts bound the fault to
loop-done / ctx_publish / validate:census / ast_reset / lexer_release / reclaim; the
`[post-hir-validation-fatal]` line names any dropped module outright. Do not bisect by
module before reading that trace — UPDATE 3 supersedes the bisect.

Disposition: BLOCKED. Header flipped OPEN → BLOCKED 2026-11-11 (lane p3-comp9).

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with the recorded status: OPEN — sole remaining stage-3 blocker after the ZeroKind and import fixes; the verbatim grant (sanctioned native-build/bootstrap run) is re-recorded intact in the boot15 addendum. No in-lane change.

## Triage 2026-12-11 (subsystem plan 4 bootstrap-gated, a10fa9d4/sub4, base release/1.0.0 9646b50035e)

Verdict: **needs-artifact:stage3 (close candidate)**. Left open. No admitted Stage 3 or Stage 4 artifact exists on this host, and a concurrent bootstrap blocked starting one.

Datapoint only, not admission evidence: on aarch64-unknown-linux-gnu, the admitted Stage 2 of pin `35861602ee8f` (an ancestor of this base) ran an UNSANCTIONED, unreceipted direct replay of the official Stage 3 argv/env. It used LLVM, dynload, `--threads 1`, `MemoryMax=48G` and entry closure `src/app/cli/main.spl`, and finished with rc=0 on 2026-12-08. It produced `/home/yoon/dev/stage3-direct-20261208/simple` (48,796,568 B, sha256 `6d4214e8b462d5c7…`; `--version` prints `Simple v1.0.0-rc.1`). Its build.log has 0 SEGV lines and complete load_sources/parse/hir/MIR phase markers. It passed phase-3 HIR/typecheck on the same arch with no silent worker death.

Artifact needed to settle this record: one receipted aarch64 Stage 3 run that passes phase 3.

## 2026-12-20 — Wave C3-B Verification (`linux_aarch64_gb10`, `source_sha=7cbc4ffcdb93b9dddb6fdd909ce924fb137cd935`)

- Verified in-tree worker signal normalization (`-(128+signo)` -> `SIGSEGV(11)` in `shard_worker_reap_v1.spl` and `native_build_exit_status.spl`, durable child exit receipts in `native_file_worker_v1.spl`, and `dumped core` diagnostic retention in `native_build_main.spl`) alongside the fail-closed post-HIR `Dict<text, HirModule>` aggregate census (`phase3:hir:validate:dict_census:start/done` and `[post-hir-validation-fatal]` in `driver_hir_pipeline_support.spl` and `driver_hir_post_validation_gate_facts_v1.spl`).
- Added and verified distinct failing-worker + completed-window unit specs under `MemoryMax=8G` (`SIMPLE_PHASE_RSS=1`, `SIMPLE_COMPILER_PHASE_PROFILE=1`):
  - Reproducer (failing-worker crash classification & partial-drop fatal census): `test/01_unit/compiler/driver/stage3_hir_worker_crash_classification_reproducer_spec.spl` (`3/3 PASS`).
  - Prevention (ordered post-HIR-loop crash-window receipts & fallback safety): `test/01_unit/compiler/driver/stage3_hir_post_loop_window_receipts_prevention_spec.spl` (`2/2 PASS`, `rss_kib=2703376..2746476`, `peak_kib=2755260`, `swap_kib=0`).
  - Neighbor lane contract: `test/01_unit/app/cli/native_build_bootstrap_lane_contract_spec.spl` (`8/8 PASS`).
- Moved `open -> verification_pending` (`confidence=reviewed`) awaiting full-closure Stage-3 self-host HIR typecheck replay under `KILL_SIMPLE_MEM_MB=65536` (`>8 GiB` RSS). Evidence: `doc/08_tracking/evidence/wave_c3b_2026-12-20.md`.
