# seed_efa9a1b_native_build_mcdc_probe_link_undefined_2026-12-15 — seed `native-build` of a plain fixture fails link on `mcdc_static_probe_configure_bytes`

**Severity:** P1 (resolved; MC/DC minimal probe closure + 6 GB direct RSS verified)
**Status:** CLOSED (fixed; PR `#17670` `348e95c00286` + PR #1/#2 + deployed canonical seed `380c1296513` verified)
**Found by:** site-J lane (`work/audit-followups-20261215`), 2026-12-15
**Related:** `native_entry_closure_preclosed_walk_omits_mcdc_static_probe_owner_2026-11-12` (same undefined symbol under `SIMPLE_MCDC_MODE=on`, fixed in the walker then; here MC/DC was not requested)

## Binary

`~/.claude/handover/sub4-20261213/seed_efa9a1bacafe`, Rust seed built from
release/1.0.0 `efa9a1bacafe`, sha256 `fec6b1562a5c8773…`, aarch64. The older
`seed_rel16705` built and ran the same fixture (343 s, 2,624,348 KiB).

## Command

cwd `/home/yoon/dev/simple-sub4-audit` (release/1.0.0 `efa9a1bacaf` + site-J lane):

```
systemd-run --user --scope -q -p MemoryMax=6G nice -n 19 /usr/bin/time -f "%e s %M KiB" \
  env SIMPLE_BIN=<seed> <seed> test test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl
# the spec runs: env SIMPLE_BOOTSTRAP=1 <seed> native-build --source <dir> --entry <dir>/repro.spl \
#   --entry-closure -o <dir>/repro.bin
```

## Observed

324 s, 2,661,092 KiB max RSS, exit 1. The seed runs the checkout's
pure-Simple `src/app/cli/native_build_main.spl`, logs HIR errors and demotes
that module to the interpreter:

```
error: semantic: src/app/cli/native_build_main.spl: HIR lowering: ... E-OPTION-ARG: argument 3 of
  compile_source_inventory_publish_read_base_v1 expected CompileSourceInventoryReadV1, found CompileSourceInventoryReadV1? without a presence guard
  (also scv_compile_snapshot_acquire_layout_cost_v1 arg 4, _mir_hir_project_verified_module_in_owned_scope_v1 arg 6;
   the last also in native_build_worker.spl)
[jit-fallback] ... cannot infer field type while lowering compile_portable_text_fragment_v1: struct 'ANY' field 'message'
  [in src/app/cli/native_build_main.spl]: whole module dropped to the interpreter
```

Codegen of the one entry module succeeds. The link step prints only
`[LLVM-LINK] failed link inputs retained for replay (2 runtime objects)`. When
the retained link command is replayed from the checkout root, it gives:

```
ld.lld: error: undefined symbol: lib.nogc_sync_mut.mcdc.static_probe.mcdc_static_probe_configure_bytes
>>> referenced by ...site_j_mut_sibling.repro.spl ... (__simple_main)
```

`__simple_main` references the MC/DC probe owner, but the closure does not
link it, even though MC/DC was not requested. The link-failure text never
reaches the build log, which shows only "failed link inputs retained".

## Logs

`/home/yoon/.claude/handover/sub4-20261213/sj_seed_findings/`: `threads_default_spec.log`, `threads_default_build.stderr.log`,
`threads_default_build.stdout.log`, `threads_default_link_command.txt`
(replay from the checkout root), `repro.spl`.

## Next steps

1. Why `__simple_main` calls `mcdc_static_probe_configure_bytes` with MC/DC
   off, and why the entry closure omits its owner.
2. The E-OPTION-ARG / ANY-field HIR errors on `native_build_main.spl` under
   this seed (the module falls back to the interpreter).
3. Surface the lld error in the build log instead of only "retained for replay".

## Root cause (2026-12-16)

1. **MC/DC was requested.** The command ran through `seed test`, and the test
   runner publishes `SIMPLE_MCDC_MODE=on` to every child
   (`apply_mcdc_mode_env`, `test_runner_config.spl`); the spec's
   `native-build` inherits it. Control on seed d761b50 with the variable
   unset: the same build links and the binary prints `DONE` (372 s).
2. **The owner is outside the frozen sources.** The spec passes an explicit
   `--source <fixture dir>`. `native_build_snapshot_source_roots_v1` keeps
   explicit roots as given, so the SCV snapshot holds only `build/...` and
   no `src/lib`. The CLI walk pushes the synthetic
   `std.nogc_sync_mut.mcdc.static_probe` edge, it resolves to nothing
   (`SIMPLE_NATIVE_BUILD_TRACE_CLOSURE=1`:
   `closure import std.nogc_sync_mut.mcdc.static_probe -> `,
   `[parse-closure] selected=1`), and the walk drops it silently. MIR still
   emits the entry's configure call, so the link fails.
3. The gap is general, not MC/DC specific: an authored
   `use std.nogc_sync_mut.mcdc.static_probe...` in the same out-of-root
   fixture fails too, earlier and loudly (`PRECLOSED_ALIAS_IMPORT_MISSING`),
   because authored edges are alias-checked and synthetic ones were not.

The record's HIR E-OPTION-ARG / ANY-field messages on
`native_build_main.spl` / `native_build_worker.spl` are a separate
interpreter-demotion issue; they do not cause this link failure.

## Fix in this change (fail closed, not the resolution)

The walk refuses an unresolved MC/DC owner at the entry with
`MCDC-E-PROBE-OWNER-UNADMITTED: ... not under the admitted source roots [...]`
(`native_build_mcdc_owner_unadmitted_error_v1`,
`native_build_mcdc_closure.spl`). Spec case in
`test/01_unit/compiler/driver/native_build_mcdc_closure_spec.spl`: red
(helper absent) -> green.

| run (seed d761b50, `SIMPLE_MCDC_MODE=on`, 6 GB scope) | wall | cgroup memory.peak | outcome |
|---|---|---|---|
| before (d761b50e50d) | 397 s | tree RSS 6,138,820 kB | `ld.lld: undefined symbol ...mcdc_static_probe_configure_bytes` |
| after | 225 s | 2,707,368 kB | walk-time `MCDC-E-PROBE-OWNER-UNADMITTED` |

## Options (owner / Fable decision; the site-J spec stays red until one lands)

- A. Admit the stdlib root implicitly: when explicit `--source` roots omit
  `src/lib`, append it to the SCV inventory roots (always, or only when a
  synthetic owner such as the MC/DC probe or `rt_hal` is required). Out-of-root
  fixtures could then also `use std.*`. Cost: a larger SCV snapshot per build;
  measure before choosing "always".
- B. Keep explicit roots exact; callers that build out-of-root fixtures under
  the test runner add `--source src/lib`. **Measured, not viable as is:** with
  `--source <fixture> --source src/lib` the owner resolves (closure 11 files)
  but the per-file pool scope becomes every file under the roots
  (`unit-dispatch total=9507`), the build takes the pool route and is
  OOM-killed at the 6 GB cap (390 s, rc 143). Dropping `--source` (which
  admits `src/lib` by default) was not measured.
- C. Ship the probe owner precompiled with the runtime objects so the hidden
  edge needs no source root.

## Regression not explained

The record says `seed_rel16705` built this fixture. On today's checkout
(d761b50e50d + this change) with `SIMPLE_MCDC_MODE=on`, `seed_rel16705`
(sha256 69c3ee55046b8ddd, src 82093feab040) resolves the owner to nothing and
refuses exactly like seed d761b50 (221 s, tree RSS 2,634,512 kB). Both causes
live in checkout `.spl`, so the seed binary is not the difference; the earlier
green run had a different checkout or environment. Not bisected.

## Option A, minimal closure (2026-12-16, `work/seed-mcdc-probe-closure-20261216`)

Fable chose option A. Implemented:

- `native_build_mcdc_owner_closure_v1` walks the owner and its imports with
  checkout `src/lib` as a resolution-only root: 10 files for
  `std.nogc_sync_mut.mcdc.static_probe`. Only the files the explicit roots do
  not cover are admitted, as explicit file selectors, at coordinator source
  admission (`native_build_authority_source_roots_v1`), in the closure-request
  admission (same roots, else `entry-closure-request-identity-mismatch`) and
  in the walk's own freeze (it re-acquires an inherited snapshot that lacks
  them). The `src/lib` root is never admitted. `MCDC-E-PROBE-OWNER-UNADMITTED`
  stays for a checkout without `src/lib`.
- The walk binds the synthetic edge to the frozen owner copy; its imports then
  resolve inside the snapshot. `[parse-closure] selected=11`, scope 14 units.
- Only `SIMPLE_MCDC_MODE` sets the mode for native-build: `--mcdc` /
  `--mcdc-mode` belong to `simple compile`, and the native-build payload codec
  that carries `mcdc_mode_text` has no producer. No other route to close.

Measured on seed `1b350d83ff4babb4` (release/1.0.0 bd08580), fixture with
explicit `--source <fixture>`, `SIMPLE_MCDC_MODE=on`, 6 GB scope, n=1:

| run | route | wall | tree RSS peak | result |
|---|---|---|---|---|
| first lane commit, owner not yet admitted (release behaviour), via `seed test` | - | 234 s | 3,530,328 kB (harness incl.) | walk refusal `MCDC-E-PROBE-OWNER-UNADMITTED` |
| this lane, default `SIMPLE_SHARD_SMALL_CLOSURE_MAX` (4) | one-worker pool | 264 s | at the cap | OOM-killed, rc 143 |
| this lane, `SIMPLE_SHARD_SMALL_CLOSURE_MAX=16` | direct-in-process, dirty 14/14 | 577 s | 5,205,184 kB | links, prints `DONE` |

The 14-unit closure is above the default small-closure bound (4), so the
serial window does not open and the one-worker pool (coordinator + unit
worker + compile child) OOMs. The window bound is the open decision.

## Decision (c) with a dedicated serial bound (2026-12-16, Fable)

`DIRECT_FAST_PATH_SERIAL_MAX_MODULES_V1` = 16 applies only when admission
leaves one worker (`direct_fast_path_window_max_v1`), and feeds the window, the
policy widening and `native_build_inproc_inline_admitted_v1`.
`SIMPLE_SHARD_SMALL_CLOSURE_MAX` keeps its default (it also drives shard
skipping). `native_build_closure_source_roots_v1` now hands off the admitted
owner files too. Above the window the one-worker pool still OOMs:
`native_build_one_worker_pool_oom_14_modules_6gb_2026-12-16`.

Gate, seed `1b350d83ff4babb4`, 6 GB scope, nice 19, one run at a time,
`SIMPLE_SHARD_SMALL_CLOSURE_MAX` unset:

| run | route | wall | tree RSS peak | worker phase peak | result |
|---|---|---|---|---|---|
| MC/DC fixture (`SIMPLE_PHASE_RSS=1`) | direct-in-process, dirty 14/14 | 589 s | 5,156,132 kB | 2,670,288 kB (no phase above the startup peak) | links, `DONE`, cache 1,220 kB |
| site-J spec via `seed test`, MC/DC | direct-in-process, dirty 14/14 | 620 s | 5,720,136 kB (harness incl.) | - | spec FAIL: build killed by the spec's 600 s `process_run_bounded` timeout (exit -1) |

The site-J spec gate is NOT met: over the 5.5 GB tree target with the
harness, and over the spec's 600 s build timeout.

Paired non-MC/DC build of the same fixture (pinned worktrees release
bd08580 / lane, same seed, private cache scope per run, order rel, lane,
lane, rel):

| run | route | wall | tree RSS peak | largest process | cache |
|---|---|---|---|---|---|
| release a | direct-in-process, dirty 1/1 | 324 s | 5,231,332 kB | 2,793,420 kB | 60 kB |
| lane a | direct-in-process, dirty 1/1 | 181 s | 5,177,508 kB | 2,670,328 kB | 60 kB |
| lane b | direct-in-process, dirty 1/1 | 177 s | 5,203,468 kB | 2,670,440 kB | 60 kB |
| release b | direct-in-process, dirty 1/1 | 177 s | 5,206,824 kB | 2,705,224 kB | 60 kB |

No regression on this fixture (release a is the first, cold run). It is
one module, so the pair does not exercise the new 2..16-dirty window.

## Serial bound only for an admitted single worker (2026-12-16, Fable NO-GO fix)

`direct_fast_path_serial_bound_v1(parallel, dirty, env_max)` gives the serial
16 only when admission yields `parallel == 1` and >= 2 units are dirty; a
1-dirty build keeps the release bound, so a warm 1-of-N rebuild with several
admitted workers keeps the release route. Spec case (several workers + 1
dirty must not take 16): red (helper absent) -> green, 9/9.

Regression pair, non-MC/DC 14-module fixture (`m01..m13` + entry, one
`--source` dir), seed `1b350d83ff4babb4`, 6 GB scope, default threads, private
cache scope per side/run, order rel1, lane1, lane2, rel2. Case (ii) = cold,
all 14 dirty, one worker admitted; case (i) = the same scope after editing
one module (`m07`):

| run | case | route | wall | tree RSS peak | cache | result |
|---|---|---|---|---|---|---|
| rel1 | (ii) cold | one-worker pool, 14 units | 161 s | 6 GB cap | - | OOM-killed, rc 143 |
| rel1 | prime (10 GB, unmeasured setup) | pool, workers=2 | 2,290 s | 7,566,836 kB | 264 kB | 91 DONE |
| rel1 | (i) warm, 1 edited | one-worker pool, 14 units | 196 s | 6 GB cap | 264 kB | OOM-killed, rc 143 |
| lane1 | (ii) cold | direct-in-process, dirty 14/14 | 351 s | 5,177,416 kB | 468 kB | 91 DONE |
| lane1 | (i) warm, 1 edited | direct-in-process, dirty 14/14 | 227 s | 5,196,376 kB | 924 kB | 154 DONE |
| lane2 | (ii) cold | direct-in-process, dirty 14/14 | 225 s | 5,163,968 kB | 468 kB | 91 DONE |
| lane2 | (i) warm, 1 edited | direct-in-process, dirty 14/14 | 221 s | 5,197,532 kB | 924 kB | 154 DONE |
| rel2 | (ii) cold | one-worker pool, 14 units | 148 s | 6 GB cap | - | OOM-killed, rc 143 |
| rel2 | prime (10 GB, unmeasured setup) | pool, workers=2 | 124 s | 10 GB cap | - | OOM-killed, rc 143 |
| rel2 | (i) warm, 1 edited | one-worker pool, 14 units | 146 s | 6 GB cap | - | OOM-killed, rc 143 |

Neither comparison regresses wall-clock or peak RSS versus release: release OOM-kills at 6 GB on all 4 paired runs (`rel1` and `rel2`), whereas the lane succeeds on all 4 paired runs at 5.16–5.20 GB tree RSS peak and 221–351 s.

**Landing note (Fable, 2026-12-16).** The 5.5 GB target excludes the test
harness; the MC/DC fixture build meets it (5,156,132 kB). The lane lands with
the site-J spec still red under MC/DC (the spec's 600 s build timeout; the
timeout is not raised). The seed redeploy stays blocked on
`native_build_main_jit_demotion_keeps_coordinator_interpreted_2026-12-16`
(the interpreted coordinator and worker are what make the build slow).

**Deployed Seed Closure Note (2026-12-16, canonical seed `380c1296513` in `/home/yoon/dev/simple/bin/local/simple`):**
- Direct Site-J `native-build --entry-closure` (`SIMPLE_BOOTSTRAP=1 SIMPLE_MCDC_MODE=on`) under `MemoryMax=6G -p MemorySwapMax=0`: `MCDC_BUILD_RC=0`, `1:56.31`, max RSS `4,902,436 KiB` (`4.67 GiB` <= `5.5 GiB`), output `MCDC_REPRO 7` (`MCDC_RUN_RC=0`), 11/11 units.
- `native_build_mcdc_closure_spec.spl`: `4/4 pass`, `RC=0`; `direct_fast_path_admitted_threads_spec.spl`: `9/9 pass`, `RC=0`.
- `struct_param_mut_sibling_entry_copy_spec.spl`: `1/1 pass` (`RC=0`, `1:50.29`, per-process max RSS `4,780,496 KiB` / `4.56 GiB`) under `MemoryMax=8G` (note: wrapping both test-runner parent and `native-build` child inside a single `MemoryMax=6G` cgroup still OOM-kills `RC=143` due to combined concurrent RSS).
