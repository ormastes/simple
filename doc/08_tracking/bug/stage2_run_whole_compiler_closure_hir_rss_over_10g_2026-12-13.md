# Stage 2 `run` of a spec that imports the whole compiler peaks above 10 GB

- **Id:** stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13
- **Status:** closed (2026-12-13; verified on rebuilt Stage 2 `74879bd2079f1d05`, see "Verification on a rebuilt Stage 2")
- **Severity:** P2 (breaks the 6 GB owner rule; such specs cannot run on Stage 2)
- **Found:** 2026-12-13, lane sub4-s2-leak, as the residual of
  `stage2_interp_copyout_spec_segv_over_8g_2026-12-13` (closed for the
  per-call interpreter garbage)
- **Binary:** Stage 2 `76a9ee98c22e620a` (release/1.0.0 + `ab8573c6001`),
  kept at `~/.claude/handover/sub4-20261213/stage2_ab8573c`

## Measurement

`<stage2> run <spec>`, `MemoryMax=10G`, one run at a time, `%M` from `/usr/bin/time`:

| spec | modules lowered | result | wall | peak |
|---|---|---|---|---|
| `interpreter_mut_param_copyout_spec` | 802 / 802 | rc 1, 0/50 | 919.3 s | 10,498,768 KiB |
| `interpreter_backend_index_store_owned_spec` | about 800 | rc 1, 0/4 | 886.8 s | 10,506,780 KiB |

Both runs lower every module, then stop in the first example on the
`me` struct-receiver refusal, which is tracked separately as
`backend_interp_me_struct_receiver_no_copy_back_2026-12-13`. Both peaks sit
at the 10G cap, so the uncapped peak is at least this high. The older Stage 2,
`23f794da`, peaked at 12.0 GB on the copy-out spec under a 20G cap.

Specs that import only the linker do fit in 6 GB on the same binary:
xray (296 modules) peaks at 5,641,844 KiB.

## Known terms (from the parent bug)

- HIR lowering in `run` mode grows RSS by about 6-7 MB per module, and the
  growth is monotonic. Every non-entry module also takes `unstub_reparse`
  (since `0c3ed11d681`).
- RSS jumps about 3 GB after HIR lowering ends, during the post-HIR passes and
  the start of interpretation.

`hir_phase_rss_slope_retained_bodies_2026-11-19` covers the same retention
class on the `native-build` MIR-shard path, and its fix (interface-only shard
HIR) does not apply to `run`. That is why this bug is filed separately.

## Logs

`~/.claude/handover/sub4-20261213/leak_s2_copyout_spec.{log,time}`, and the
`interpreter_backend_index_store_owned_spec` run in `leak_s2_summary.txt`.

## Diagnosis (2026-12-13, lane sub4-s2-closure)

Binary: Stage 2 `badde2e15245e4bf` (`stage2_d471afe`). Runs used
`MemoryMax=10G`, `SIMPLE_PHASE_RSS=1`, and either `SIMPLE_MEM_SNAPSHOT_FILE`
or a gdb launcher (`prof.py`, which breaks at the per-module lowering
boundaries and reads VmRSS and `rt_heap_registry_count`).

**The closure was the dominant term, and most of it was dead weight.**
`imports_only.spl` has the spec's nine `use` lines and a trivial `main`.
It lowers 802 modules: parse ends at 3.06 GB, HIR ends at 9.51 GB, and the
run peaks at 10.50 GB (the cap) after 922 s. Two import edges pulled in
code that no interpreter spec runs:

- **`env.spl` → `backend_api` (286 modules).** `env.spl` imported
  `backend_api.{Backend}` only to type `EvalContext.backend`. Every
  constructor actually stores the interpreter there (`backend: self`,
  `self.interp`), and nothing reads the field as a `CompilerBackend`.
  `backend_api` imports `backend_helpers` and `codegen_factory`, which
  bring in all of MIR lowering, the 48 `mir_opt` modules and the LLVM
  backend. That is 103 `50.mir`, 56 `60.mir_opt` and 45 `70.backend`
  modules, among others.
- **The `compiler.core` facade (54 modules).** Nine HIR lowering files took
  `decl_get_*`, `stmt_*`, `expr_*`, `TOK_*` and `int_to_str` from the
  `compiler.core` package root. That root declares every frontend core
  module, so it also brings in the 26-module legacy tree interpreter (with
  `app.debug`, `units`, `testing.mock`). `lowering_helpers.spl` already
  imported the same names from the leaf modules.

**Per-module HIR retention is object count, not fragmentation.** On the
296-module xray closure, gdb puts net retention at about 4.7M heap objects
(about 1.2 GB, roughly 260 B of RSS per object in both the parse and HIR
phases). The split:

- the promoted, re-parsed `ParserModule` (`unstub_reparse`): 1.08M objects,
  155 MB;
- lowering (HIR bodies, symbol tables and memos): 3.84M objects net.

Mass arrives in spikes. The median per-module RSS step is 56 KiB, but
some single modules cost 35-153 MB on first touch.

**The post-HIR jump is execution garbage, not setup.** The ownership check
and interpreter index building together add 43 MB on xray. With a trivial
`main`, xray's peak is 2.22 GB, against 5.6 GB with its 8 examples.

## Fix

- `c72640f2d45`: `EvalContext.backend` is typed `InterpreterBackendImpl`,
  the type it actually holds, so the `backend_api` edge is gone. The edit
  is in `env.spl`. It is two lines on line 13 and line 93, in a file another
  lane is editing for aliasing.
- `1a674f3bd0b`: the nine HIR files import from
  `compiler.core.{ast,ast_stmt,ast_expr,tokens,types}` instead of the
  facade.
- Margin, not on this branch: `7abf3afabf4` (branch
  `work/sub4-reparse-in-scope-20261213`) parses `unstub_reparse` inside the
  per-file HIR transient scope (`lower_retained_reparsed_source_v1`), as the
  streaming and shard paths already do. The re-parsed AST would then die with
  the scope instead of staying resident beside `ctx.modules[name]`; the xray
  split puts that at about 13% of HIR growth. It is a compiled driver change
  with no execution coverage yet, so it stays off this branch until a
  Stage 2 built from it passes.

The two import edits take effect on the existing binary, because `run`
lowers the spec's closure from source.

## Result (source fixes on Stage 2 `badde2e1`, before the rebuild)

| run | modules | parse end | HIR end | peak | wall | terminal |
|---|---|---|---|---|---|---|
| `imports_only.spl`, base | 802 | 3.06 GB | 9.51 GB | 10,504,468 KiB (cap) | 922.6 s | `ok` |
| `imports_only.spl`, `env.spl` edge cut | 516 | 2.06 GB | 4.92 GB | 5,108,228 KiB | 395.3 s | `ok` |
| `interpreter_mut_param_copyout_spec`, `env.spl` edge cut | 516 | 2.06 GB | 4.92 GB | 6,334,116 KiB | 467.9 s | me-receiver refusal |
| `interpreter_mut_param_copyout_spec`, both edges cut | 462 | 1.74 GB | 4.32 GB | **4,737,740 KiB** | 332.3 s | me-receiver refusal |
| `interpreter_backend_index_store_owned_spec`, both edges cut | 462 | 1.76 GB | 4.34 GB | **5,896,868 KiB** | 308.6 s | me-receiver refusal |

The terminal error is unchanged: `struct field assignment through self is
not written back to the caller`, as on `76a9ee98`. Both specs now run under
6 GB, and wall time falls by about 2.8x.

Regressions on the seed (`bin/local/simple` `54d7f96f51a6733b`), same-binary
A/B against the base sources, warm:

| spec | base | fixed |
|---|---|---|
| xray | 8/8, 3.04 s, 335,772 KiB | 8/8, 3.13 s, 335,800 KiB |
| alias | 2/2, 2.14 s, 336,112 KiB | 2/2, 2.03 s, 335,384 KiB |
| item4 | 11/11, 2.23 s, 335,944 KiB | 11/11, 2.20 s, 336,108 KiB |
| `interpreter_array_index_store_alias_direct_spec` | 9/9, 2.13 s, 334,868 KiB | 9/9, 2.12 s, 334,980 KiB |

The four specs above do not load the changed files. The two target specs do,
so they were also run on the seed, same-binary A/B, warm:

| spec | base | fixed |
|---|---|---|
| `interpreter_mut_param_copyout_spec` | 53/53, 28.69 s, 989,520 KiB | 53/53, 24.71 s, 674,548 KiB |
| `interpreter_backend_index_store_owned_spec` | 4/4, 9.82 s, 987,876 KiB | 4/4, 7.12 s, 675,372 KiB |

A repeat of the index-store spec on Stage 2 without `SIMPLE_PHASE_RSS` peaks
at 5,893,752 KiB (328.2 s). That is 6% under 6 GiB (6,291,456 KiB), and
1.8% under 6,000,000 KiB.

`stage3_hir_lowerer_reuse_contract_spec`, which pins the driver helper's
text, passes 7/7 on the seed.

## Verification on a rebuilt Stage 2

Stage 2 `74879bd2079f1d05` was built from `6db3fc71062` (this branch rebased on
release `b31bd3ca2c7`) with `bootstrap-from-scratch.sh --full-bootstrap
--stop-after-stage2 --defer-stage2-compiler-tests --jobs=1` under the shared
flock: `VERDICT — DEFERRED ... exit=0`, 12:07 to 13:07. So the
`env.spl` <-> `interpreter.spl` mutual import compiles natively. The binary
is kept at `~/.claude/handover/sub4-20261213/stage2_6db3fc7`; build output was
deleted. Runs: `run <spec>`, `MemoryMax=10G`, one at a time, no
`SIMPLE_PHASE_RSS`:

| spec | result | wall | peak |
|---|---|---|---|
| `interpreter_mut_param_copyout_spec` (462 modules) | rc 1, me-receiver refusal (unchanged) | 356.0 s | 5,932,304 KiB |
| `interpreter_backend_index_store_owned_spec` (462 modules) | rc 1, me-receiver refusal (unchanged) | 355.5 s | 5,518,032 KiB |
| xray | 8/8 | 159.4 s | 5,745,592 KiB |
| alias | 2/2 | 29.0 s | 836,732 KiB |
| item4 | 11/11 | 44.0 s | 1,150,728 KiB |
| `interpreter_array_index_store_alias_direct_spec` | 9/9 | 30.8 s | 985,572 KiB |

Pass counts match the earlier Stage 2 (`d471afe`: 8/8, 2/2, 11/11, 9/9).
Both target specs are under 6 GB (6,291,456 KiB) and under 6,000,000 KiB.
Margins are thin: copy-out moved from 4.74 GB on `badde2e1` to 5.93 GB here,
all of it above HIR end, in the first example's interpreted work, on a
release base that moved by about 40 merges. Treat 6 GB as a live budget for
these specs, not a solved one.

Before the rebuild, the first build attempt waited from 10:48 to 11:30 for
disk, then queued behind the alias lane under the lock.

**What this close does and does not cover.** It covers the two specs as they
run today: they abort in their first example on the `me` struct-receiver
refusal (`backend_interp_me_struct_receiver_no_copy_back_2026-12-13`). The
peak above HIR end is that example's own interpreted work: +0.4 GB for the
copy-out spec and +1.55 GB for the index-store spec. Once the me-receiver
bug is fixed, the specs will run all their examples (50 and 4). Interpreter
execution garbage is the remaining term (xray: +3.4 GB over 8 examples), so
the 6 GB rule has to be re-measured then.

Evidence: `~/.claude/handover/sub4-20261213/closure_rss/`.

close_evidence reproducer=test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl prevention=test/01_unit/compiler/backend/interpreter_backend_index_store_owned_spec.spl stage2=74879bd2079f1d05 peak_kib=5932304 limit=6GB
