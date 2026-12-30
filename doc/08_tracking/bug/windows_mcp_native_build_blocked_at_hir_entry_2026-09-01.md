# Windows: MCP native build reaches HIR entry, then aborts — MIR error count still unobtainable

- **Filed:** 2026-09-01
Status: VERIFICATION_PENDING (P3) — 2026-12-20 wave1-vp: PR #18832 mcp_native_helper_imports_spec 3/3 PASS; awaiting pure-Simple Stage-4 MSVC native-build verification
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

## 2026-11-30 p3-x3 — WHERE `main_dispatch.spl` spends its time: import-closure walk + 24-entry parse-cache thrash (Windows; the Windows-vs-Linux multiplier is NOT explained)

Seed: built from this branch at `C:/dev/lanes/p3-x3-target/release/simple.exe`
(adds the gated `SIMPLE_TRACE_IMPORT_LOAD=1` tracer in
`src/compiler_rust/compiler/src/hir/lower/import_loader.rs`). **Held:** the tracer did not land with this record; it waits for a Fable seed review on branch `work/p3-x3-20261129` (commit `a5560d8a016`). Binary identity:
the segment table below ran on the 69116416-byte build of 2026-11-30 03:19;
the earlier phase-only runs used the 68832768-byte (01:23) and 68939776-byte
(02:13) builds of the same branch plus one run on the p3-wb seed
(`C:/dev/lanes/p3-wb-target/release/simple.exe`, 68937728 B). The tracer is
inert when the env var is unset. Command, fresh `SIMPLE_CACHE_SCOPE` per run,
runs back to back, never concurrent:

```
SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_NATIVE_FILE_TIMING=1 SIMPLE_TRACE_IMPORT_LOAD=1 \
  SIMPLE_CACHE_SCOPE=<fresh> sh scripts/perf/measure-peak-rss.shs -- simple.exe native-build \
  --source src/compiler --source src/app --source src/lib --entry-closure \
  --entry src/app/mcp/main_dispatch.spl -o out.exe
```

**Phase profile (`SIMPLE_NATIVE_FILE_TIMING=1`), 4 runs at the default cache:**
`parse` 0.19-0.22s, `pre_hir` 2.1-4.4s, **`hir` 284-348s**, `mir` 0.6-0.7s,
`codegen` 0.9-1.2s; file wall 291-355s, cpu 205-238s (32 workers, loaded host —
the 300s budget is wall-clock and cpu stays under it).

**Inside `hir`: the first import to reach the compiler closure costs ~90%.**
`fn _dispatch_ip_source` does `use app.mcp.main_lazy_source_tools.{handle_source_open, handle_set_visibility}`;
that module imports `app.source_view.service` and
`app.simple_lsp_mcp.visibility_state`, through which the compiler frontend is
reached (no other `main_lazy_*` handler imports `compiler.*`/`app.cli`
directly). That single `load_imported_types` call took 256-303s: **1787
uncached walks over 562 units, 0 failures**; walks == distinct
`(unit, target)` keys, e.g. `compiler/10.frontend/core/ast.spl` 174 walks for
174 distinct targets, `types.spl` 91, `lexer.spl` 29. The figure is
order-dependent (later imports in the file run warm); all other
function-local uses in the file total ~25s.

Segment split (exclusive of nested walks), default cache vs
`SIMPLE_PARSED_SOURCE_CACHE_MAX=1024`, same binary, one run each:

| | default (24/thread) | cache 1024 |
|---|---|---|
| that import | 256.4s | 143.7s |
| AST parses on the thread | **1321** (562 units) | 569 |
| parse at walk entry | 104.7s | 8.1s |
| preregister loop (incl. first parses) | 72.1s | 54.9s |
| dependency loop (cached-hit path) | 51.7s | 52.3s |
| symbol registration | 20.5s | 20.7s |
| `main_dispatch` hir / file wall | 284.2s / 291.3s | 164.5s / 171.5s |
| build peak RSS (`measure-peak-rss`, ps-sample) | **1.95 GB** | **8.57 GB** |

(Both builds failed — 450 vs 368 modules compiled before the admission rule
stopped them — so their total walls are not comparable and are not reported.)

Where the time goes, in cost order:
1. **Parse-cache thrash.** Compile workers cap the thread-local
   `PARSED_SOURCE_CACHE` at 24 (`PARSED_SOURCE_CACHE_COMPILE_MAX_DEFAULT`,
   `module_cache.rs:54`), but one file's import walk touches 562 units, so ASTs
   are evicted and re-parsed (~750 re-parses, ~100s). Raising the cap fixes the
   time but multiplies memory by ~4.4x because every one of the 32 workers keeps
   its own copy — **not acceptable as the fix**; the cap was not changed.
2. **Per-target re-walk.** A unit is walked once per distinct import target set;
   each walk re-runs its whole dependency loop even though every dependency
   request is then a cache hit (~52s of cached-hit path overhead, ~29 ms/walk),
   plus registration (~20s).
3. The import itself is heavy by design: the MCP dispatcher's source tools pull
   in the compiler frontend.

**What this does NOT explain:** every count above (cap 24, 1787 walks, 1321
parses) is platform-independent, yet the 2026-11-29 Linux aarch64 probe built all
915 modules within 45s while here one file burns 205-238s of CPU. These numbers
locate the cost; they do not show why Windows is that much slower per unit of
work. The allocator choice is not the difference (mimalloc is the default
`#[global_allocator]` on every platform, `driver/Cargo.toml:103`). Contention
discriminator: see the `--threads 4` addendum below — it shows the multiplier is CPU inflation at 32 workers.

It is **not specific to `main_dispatch.spl`**: in the same builds
`perf_analysis_rule.spl` (hir 229s; its compiler import: 915 walks / 428 parses),
`entry_and_fixes.spl` (hir 240s; 1712 walks / 1189 parses),
`symbol_views.spl` (hir 282s; 1728 walks / 1257 parses),
`feature_visibility.spl` and `traceability_and_assertions.spl` ran 288-311s
wall. Independently, `parser_stmts.spl` (3153 lines) spends 56-226s in
**codegen** across runs (hir 76-82s) and timed out once on that alone. Each
build had 1-4 timeouts; editing `main_dispatch.spl` alone cannot unblock the
entry-closure build.

**Fix sketch (seed, not attempted — exceeds the P3 box; premises marked):**
parse each closure file once per PROCESS, not per worker thread, via an
immutable `Arc<Module>` map built before the parallel phase and shared by all
workers without locks. UNVERIFIED premises: (a) `simple_parser::ast::Module` is
`Send + Sync` (only `parser/src/ast*` was grepped for `Rc`/`RefCell`, none
found); (b) discovery already parses every closure file once
(`pipeline/native_project/discovery.rs:929`) but with its own OS-branch / cfg
preprocessing, so reusing those ASTs needs proof that it matches
`parsed_imported_module`'s cfg pipeline. Second, skip the dependency loop on a
repeat walk of a unit whose previous walk's dependency loads all completed
(needs proof that the `bind_imported_*` hit-path calls are idempotent for a
fixed `caller_key`, and care for cycle-skipped dependencies). Status stays
**open**: the cost is located, the Windows multiplier is not.

### 2026-11-30 p3-x3 — contention discriminator: `--threads 4` unblocks the build

Same binary (69116416 B, 03:19), fresh scope `p3x3e`, same command plus
`--threads 4` (the default resolved to 32 workers):

- `main_dispatch.spl`: **hir 42.0s, file wall 42.6s, cpu 22.6s** — for the
  *identical* work (still 1787 walks / 562 units / **1321 parses**; that import
  25.8s: parse 11.4s, prereg 8.0s, deps 3.7s, register 2.1s). At 32 workers the
  same work cost cpu 205-238s, i.e. **~10x more CPU per unit of work**.
- Slowest file in the whole build: 46.2s wall (`compiler/90.tools/lint/main.spl`);
  **0 timeouts**; `compiled=916 reused=0 failed=1`.
- The one failure is a real, unrelated HIR type error, now the next blocker:
  `src/lib/common/crypto/sha1.spl:312` `_sha1_load_be_word(block: list, ...) -> i64`
  — `error[E1003] ... declared to return i64 but returns any?` (untyped `list`
  `.get()` yields `any?`). Not fixed here.

So the Windows multiplier is **CPU inflation under 32-way parallelism**, not the
walk counts: the counts are identical at 4 and 32 workers, the CPU is not. CPU
time (not wall) inflating ~10x points at contention on something shared by the
workers (spinning/atomics on a process-global structure, allocator cross-thread
traffic, or cache/memory-bandwidth thrash on a loaded host) rather than
oversubscription alone; which one is NOT yet identified (needs a sampling
profiler at 32 vs 4 workers). Mitigation available today without code change:
`--threads 4` (or a lower default worker count on Windows). The parse-thrash
and repeat-walk costs above remain real but are second-order (~26s at 4
workers). One run at 4 workers; the host load during it was not controlled.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- `src/lib/common/crypto/sha1.spl:312` (`_sha1_load_be_word`) E1003 is already fixed in-tree by commit `7e1d7d0d05c` (`val b0: i64 = (block.get(offset) ?? 0) as i64`, etc.).
- Verified on ARM64 Linux: `sha1_spec.spl` `11/11 PASS`, `sha1_kat_spec.spl` `4/4 PASS`, `sha1_sha512_boundary_vectors_spec.spl` `8/8 PASS`, `sha1_x4_spec.spl` `6/6 PASS` (after fixing stale `std.crypto.sha1` -> `std.common.crypto.sha1` import for `sha1_x4_message`/`sha1_digest_to_hex`), and `SIMPLE_NATIVE_BUILD_RUST=1` compiled the `sha1` closure (`11/11`, 0 E1003 errors).
- Remaining 32-worker CPU inflation on Windows (`main_dispatch.spl` 284-348s vs 42s at `--threads 4`) is Windows-specific; shard status set to `blocked`.


## 2026-12-18 — Carbon Wave A W2 Windows Verification

- Lane `qsw-w2` (`ef51cbf6f7ed`, `windows-x86_64`) verified `blk_w5_win_mcp_32worker_hir_inflation` (32-worker HIR contention on `main_dispatch.spl`) remains open/unfixed; status stays **BLOCKED**.

## 2026-12-23 w5a-lane3 Update (`63867a0a3d88bc791b760e216578efddff020026`)

- `P3A` (`66a954badd2d8256bacdff5fa3aaa0f88faa0ef755561601dfdc71dbcb9f24cd`) exited `2` with `CORE-E-OPTIONAL-TOOL` (slim-core).
- `SEED` (`f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`) `--mode=interpreter` (`stage=seed`) passed `mcp_native_rc_deploy_reproducer_spec.spl` (`2/2`) and `mcp_native_helper_imports_spec.spl` (`3/3`). No `--entry-closure` build attempted.
- Added `win_interp` and `win_stage4` selector groups, normalized `route_ref`, and kept `verification_pending` for `5C-5`. Evidence: `doc/08_tracking/evidence/wave5a_lane3_2026-12-23.md`.
