# Windows: MCP native build reaches HIR entry, then aborts — MIR error count still unobtainable

- **Filed:** 2026-09-01
- **Status:** BLOCKED 2026-11-11 (lane p3-comp9; first triaged BLOCKED by lane boot16
  same day) — verification requires the ~28-min entry-closure native build of
  `src/app/mcp/main.spl`, forbidden in-lane; boot16 grant intact (re-recorded below).
  Notably the separately-owned HIR-entry blocker is now FIXED
  (`hir_register_imported_symbol_inner_self_bound_to_bool_2026-09-01`, comp7
  2026-11-11; `mcp_native_build_hir_entry_env_get_nil_len_fatal_2026-09-01`), so the
  granted run has a real chance of reaching MIR lowering and the first measurable
  MIR error count. Header flipped from "OPEN".
- **HEAD:** `da0122d819b` (detached), 18866 dirty paths in a shared worktree
- **Seed:** `src/compiler_rust/target/release/simple.exe`,
  md5 `286f66b8615dce0e0da788f0550c4008` (carries the COFF `.refptr` ->
  GotPcRel fix, `04603e026ca`)

## Reproduction

```sh
S=src/compiler_rust/target/release/simple.exe
SIMPLE_NATIVE_BUILD_WORKER=1 SIMPLE_EXECUTION_MODE=interpret SIMPLE_BINARY=$PWD/$S \
  $S run src/app/cli/native_build_worker.spl \
  --source src/compiler --source src/app --source src/lib \
  --entry-closure --entry src/app/mcp/main.spl \
  --threads 1 --cache-dir build/mcp_probe_cache \
  --output build/mcp_probe_server.exe
```

`rc=1` after ~28 minutes of wall. Final lines:

```
[frontend-cache] hits=0 misses=100 parses=100
[bootstrap-error-count] source_idx=0 point=entry count=0
error: semantic: undefined field 'symbols': cannot access field on value of type 'bool'
```

## What this establishes

**1. `method len not found on type enum` does NOT reproduce.** Zero occurrences
across the full 1,118-line build log; `method ... not found` matches **0** lines
of any kind. The blocker as reported is not observable at this HEAD with this
seed. It is most plausibly cleared by the `any?` receiver-erasure and
`env_get` nil-guard fixes that landed 2026-08-30/09-01 (`628ac26d38d`,
`040c306da80`), but this run does not prove causation — it proves only absence.
**Scope limit — read before citing this.** The build aborts at HIR entry,
so this absence is proven only for the phases that actually RAN (parse,
surface build, HIR entry). Everything downstream of the abort — MIR lowering
included — never executed, and if the enum-len failure fires there, this run
could not have seen it. Absence up to the abort point is not absence entirely.
**Do not re-file it without first reproducing it, and do not treat it as
cleared until a build gets past HIR entry.**

**2. The MCP MIR error count is still unobtainable, and the last figure of 133
remains unsuperseded.** The build aborts at HIR entry, before MIR lowering
runs, so no MIR error population is ever produced. The only count this run
emitted is `[bootstrap-error-count] source_idx=0 point=entry count=0` — that is
an ENTRY-point count, not the MIR error count, and it must not be reported as
133's successor. Anyone citing "0" from this log is citing the wrong number.

**3. The abort is the HIR-entry blocker another agent owns.**
`error: semantic: undefined field 'symbols': cannot access field on value of
type 'bool'` is the exact defect named as separately owned. Recorded here only
as the thing encountered; **not diagnosed or attributed in this lane.**

**4. Everything before HIR entry is now green on Windows.** All 100 surface
build units completed with **0** errors, 100 parses, no crashed/terminated
units. Reaching this point at all is new: before the COFF `.refptr` fix
(`04603e026ca`) the seed could not emit a single object on Windows.

Remaining non-fatal noise, for whoever picks up the HIR-entry defect: 5
`[hir-callable-dep-origin-unresolved]` lines (`Dict` and `Option` in
`app.mcp.main_lazy_ctx_tools`, `Option` in `app.mcp.main_lazy_telemetry`),
5 `unresolved type:` lines, and two `[use-warning]`s naming `rt_env_cwd`
(`std.io_runtime`) and `BackendCompileOptions`
(`compiler.common.driver_core_types`).

## Secondary Windows defect: the worker wrapper cannot spawn its own worker

The reproduction above bypasses the wrapper deliberately. Driving `native-build`
normally fails before any compilation, even on a three-line hello world:

```sh
src/compiler_rust/target/release/simple.exe native-build hello.spl -o hello_nb.exe
# rc=127
# error: native-build worker wrapper exited abnormally (signal or wait failure,
#        code -1) before producing a binary; its process group has been terminated.
```

Emitted at `src/app/cli/native_build_main.spl:675`. The parent re-execs the
interpreter as `<simple_bin> run src/app/cli/native_build_worker.spl <args>` via
`process_run_timeout_live` (`:641`). Running that exact child command **by hand
works** — it compiles and reports a normal build outcome — so the failure is in
the parent's spawn/wait, not in the worker. `code == -1` with no `[TIMEOUT:]`
marker means the wrapper died by signal or the wait itself failed.

This is the same message as
`doc/08_tracking/bug/coverage_native_build_worker_abnormal_exit_2026-08-31.md`
(OPEN); this record adds the Windows hello-world data point and the finding
that the child command succeeds standalone.

## Unblock condition

1. Fix `semantic: undefined field 'symbols' ... on value of type 'bool'` at HIR
   entry (owned elsewhere). Then re-run the command above; MIR lowering will
   run and the error count becomes measurable for the first time.
2. Independently, fix the Windows worker-wrapper spawn so `native-build` is
   usable without hand-assembling the worker invocation.

## Round-10 verdict note (2026-11-06)
Verdict: verification-pending. The repro takes ~28 min; the HIR-entry error (undefined field symbols on bool) is separately owned and was not re-run here. Command: the SIMPLE_NATIVE_BUILD_WORKER=1 native_build_worker.spl invocation from the Reproduction section, using D:/dev/wt/seed/simple.exe.


---

## Triage addendum 2026-11-11 (lane boot16)

**Verdict: BLOCKED** (root cause not owned here; verification requires a
forbidden entry-closure native build).

Unblock condition #1 — the HIR-entry defect
(`error: semantic: undefined field 'symbols': cannot access field on value of
type 'bool'`) — is explicitly owned by another agent and NOT owned in this
lane. Unblock condition #2 (the Windows worker-wrapper spawn,
`code -1`) is tracked separately in
`coverage_native_build_worker_abnormal_exit_2026-08-31.md` (OPEN).

The reproduction is an entry-closure native build, which is forbidden in this
lane ("only entry-closure native builds are forbidden"), and takes ~28 min. No
new run was attempted; this lane adds no runtime evidence.

Exact grant command to settle this row (sanctioned native-build lane, Windows
host, fresh worktree on origin/release/1.0.0):

    S=src/compiler_rust/target/release/simple.exe
    SIMPLE_NATIVE_BUILD_WORKER=1 SIMPLE_EXECUTION_MODE=interpret SIMPLE_BINARY=$PWD/$S \
      $S run src/app/cli/native_build_worker.spl \
      --source src/compiler --source src/app --source src/lib \
      --entry-closure --entry src/app/mcp/main.spl \
      --threads 1 --cache-dir build/mcp_probe_cache \
      --output build/mcp_probe_server.exe

Success = the build gets PAST HIR entry into MIR lowering and emits a real MIR
error count (superseding the last unobtainable figure of 133). Do not report the
`[bootstrap-error-count] ... point=entry count=0` line as the MIR count — that
is an entry-point count, not the MIR count.

## Triage addendum 2026-11-11 (lane comp9) — BLOCKED confirmed, boot16 grant intact

**Verdict: BLOCKED — confirms boot16 same-day triage; not re-litigated.** Same infra
wall: the acceptance criterion (get PAST HIR entry into MIR lowering and emit a real
MIR error count superseding the unobtainable 133) requires running the ~28-minute
entry-closure native build of `src/app/mcp/main.spl` — an entry-closure native build,
forbidden in this lane under the campaign routing, and beyond the ~10-min spec cap.
No new run attempted; no runtime evidence added.

Grant integrity re-verified at lane base 77be2266752d:

- boot16 verdict commit aecc800aaff7 IS an ancestor of the base; its grant text is
  present verbatim above.
- Unblock condition #1 progress since boot16 (context only, not verification): the
  separately-owned HIR-entry defect
  `undefined field 'symbols': cannot access field on value of type 'bool'` is FIXED —
  `doc/08_tracking/bug/hir_register_imported_symbol_inner_self_bound_to_bool_2026-09-01.md`
  header "FIXED 2026-11-11 (lane p3fix-comp7-20261111)" and
  `doc/08_tracking/bug/mcp_native_build_hir_entry_env_get_nil_len_fatal_2026-09-01.md`
  header "FIXED (628ac26d38d)". If those fixes hold under the entry-closure build,
  the granted run should clear HIR entry and produce the first real MIR error count.
- Unblock condition #2 (Windows worker-wrapper spawn `code -1`) remains OPEN in
  `coverage_native_build_worker_abnormal_exit_2026-08-31.md`; the grant command
  bypasses the wrapper (direct worker invocation), so it does not block the run.

Verbatim grant (from boot16 addendum, re-recorded intact, sanctioned native-build
lane, Windows host, fresh worktree on origin/release/1.0.0):

    S=src/compiler_rust/target/release/simple.exe
    SIMPLE_NATIVE_BUILD_WORKER=1 SIMPLE_EXECUTION_MODE=interpret SIMPLE_BINARY=$PWD/$S \
      $S run src/app/cli/native_build_worker.spl \
      --source src/compiler --source src/app --source src/lib \
      --entry-closure --entry src/app/mcp/main.spl \
      --threads 1 --cache-dir build/mcp_probe_cache \
      --output build/mcp_probe_server.exe

Success = the build gets PAST HIR entry into MIR lowering and emits a real MIR
error count (superseding the last unobtainable figure of 133). Do not report the
`[bootstrap-error-count] ... point=entry count=0` line as the MIR count — that
is an entry-point count, not the MIR count.

Disposition: BLOCKED. Header flipped OPEN → BLOCKED 2026-11-11 (lane p3-comp9).

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with lanes boot16/p3-comp9: BLOCKED — the verbatim grant (sanctioned native-build run) is re-recorded intact in the boot16 addendum; the Windows native-build path cannot be exercised in this lane. No in-lane change.

## 2026-11-29 p3-wd — reproduced on this Windows host with the Rust engine; new, different blocker

Seed built from this branch (`C:/dev/lanes/p3-wb-target/release/simple.exe`, 68700672 B),
llvm-mingw UCRT on PATH. The fast Rust engine (not the ~28 min interpreted worker) was used:

```
$ SIMPLE_NATIVE_BUILD_RUST=1 simple.exe native-build --source src/compiler --source src/app \
    --source src/lib --entry-closure --entry src/app/mcp/main.spl -o build/tmp/mcp.exe
[native-build] compiled=194 reused=0 failed=736 scope=scope-1f95854d8f40d507
  - src\app\mcp\main_dispatch.spl => timeout (300s)
  (other 735 = "NOT_ATTEMPTED: previous native worker timed out; refusing replacement admission")
```

So the HIR-entry abort is gone on this engine (194 modules compile; no `undefined field
'symbols'`, no enum-len error), and the blocker is now ONE module, `src/app/mcp/main_dispatch.spl`
(777 lines), whose per-file native worker exceeds the 300s budget; the admission rule then
refuses the other 735. An entry-closure build of `main_dispatch.spl` alone also had not finished
at 200s. Not diagnosed (compile-time blowup in HIR/MIR/codegen for that module; needs a
per-phase profile, e.g. bisect the dispatch function). Status stays BLOCKED/OPEN with this
sharper, reproducible shape; MIR error count still unobtainable.

## Update 2026-11-29

Checked on Linux aarch64 (`work/p3-app-remainder-20261129`):
- Inspected `src/app/mcp/main_dispatch.spl` (777 lines): uses function-local `use` imports in `_dispatch_*` handlers, linear `if name == "..."` chains in `_is_in_process_tool` / `_dispatch_ip_*`, and a 55-arm `match name:` in `_cli_passthrough_spec`.
- Probed `SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_LIB=src bin/simple native-build --source src/compiler --source src/app --source src/lib --entry-closure --entry src/app/mcp/main_dispatch.spl -o /tmp/mcp_disp_test`: compiled all 915 closure modules (`compiled=915 reused=0 failed=0`) within 45s (link failed on seed-missing `rt_value_eq`), confirming the >300s per-file worker timeout on `main_dispatch.spl` is Windows-host-specific and did not reproduce on Linux aarch64. Status remains `open`.
