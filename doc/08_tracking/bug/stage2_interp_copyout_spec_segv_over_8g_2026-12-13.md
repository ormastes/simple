# Stage 2 binary segfaults compiling interpreter_mut_param_copyout_spec and exceeds 8 GiB

**Filed:** 2026-12-13 (todo 1214 Stage 2 verification attempt)
**Status:** open (the SIGSEGV is fixed in `d96a160e0ff`; >6 GB RSS and the next blocker below remain)
**Area:** self-hosted compiler (Stage 2), HIR/enum-contract passes

A Stage 2 binary was built from release `a9cc701fc80` with
`--stop-after-stage2 --defer-stage2-compiler-tests`: sha256 `a37438b3f953e2a4...`,
wall time 2973 s, Stage 2 compile peak 1.22 GB.

It runs specs through `run` (it has no `test` command), under an 8 GiB cap:
- `interpreter_mut_param_copyout_spec` crashes with SIGSEGV (rc 139) right after all
  801 modules lower and the enum-contract pass, before any of the 50 examples runs.
  It crashed again with a 1 GiB stack, which rules out only a main-thread stack overflow. No core
  dump was captured.
- Every Stage 2 spec run hit the 8 GiB cap (8.36–8.41 GB peak). That breaks the
  6 GB owner rule.
- `mut_param_sift_sweep_spec` passes 11/11. The same copy-out spec passes 50/50 on the
  seed (`bin/local/simple`, `54d7f96f...`).

Impact: the bug `backend_interp_mut_array_param_index_store_lost_2026-12-12` cannot
be verified on Stage 2, so todo 1214 stays blocked.

Next: capture a core dump (set `ulimit -c` and `core_pattern`; apport does not save one
for this binary), get a backtrace, and measure the real RSS without the cap. Logs from
the attempt are in the session scratchpad, `s2run2_*.log` and `s2run3_copyout.log`;
the scratchpad may be wiped.

## Diagnosis (2026-12-13, lane sub4-s2-segv)

**Backtrace** (gdb, older Stage 2 `stage2-admitted/simple` from 2026-12-11, same
source of `critical_alloc_closure.spl` as release `9ad0f273150`):

```
SIGSEGV pc=critical_alloc_expr_detail+500: and x19, x21, #~7 ; ldr x22, [x19]  (x21 = 0x3 = tagged nil)
#0..#6  compiler.semantics.critical_alloc_closure.critical_alloc_expr_detail
#7..#11 critical_alloc_block_detail / critical_alloc_expr_detail
#12 critical_alloc_nodes_from_hir_v1
#13 compiler.driver.driver_hir_pipeline_passes.run_critical_alloc_closure_pass
#14 CompilerDriver.lower_and_check_retained_owner_impl   (pass right after enum-contract)
#20 app.io.CliCommands.run_commands.cli_run_file_with_links
```

**Root cause.** `HirExprKind.Range(start: HirExpr?, end: HirExpr?, ...)`, but the
`Range` arm of `critical_alloc_expr_detail` passed `start`/`end` straight into
`critical_alloc_expr_detail(expr: HirExpr)`. An open range (`xs[1..]`) supplies
None/nil, and `match expr.kind` dereferences address 0. The walk runs only when the
build contains an `@no_alloc` / `@rt(hal)` root (`has_root` pre-scan). The copy-out
spec's import closure (frontend + HIR + backend interpreter, 798 modules) contains
both a root and open ranges. Why the sift-sweep spec passed was not checked; its
closure presumably lacks a root or an open range. Why the seed passes was not
checked either; it does not execute this Stage-2-compiled pass.

Discriminating probes on the old Stage 2 (each a 10-line file):

| probe | rc |
|---|---|
| `@no_alloc` fn + `xs[1..]` | 139 |
| `@no_alloc` fn + `xs[0..2]` (closed) | no crash |
| `xs[1..]` without any root | no crash |
| imports-only file with the spec's 9 `use` lines | 139 |

**Fix.** Commit `d96a160e0ff` matches `start`/`end` with Some/None, as the arm
already did for `step`. Regression tests are in
`test/01_unit/compiler/semantics/critical_alloc_closure_spec.spl`
(`allocation detail over open ranges`): the seed went from 5/8 (red) to 8/8 (green).
A follow-up bug covers the type checker accepting `T?` -> `T`:
`option_binding_passed_to_nonoptional_param_accepted_2026-12-13.md`.

**RSS (not fixed by this change).** The old Stage 2 was run on the imports-only
file, under a 20G cap with VmRSS sampled every 2 s:

| phase | RSS at phase start |
|---|---|
| source_closure | 0.43 GB |
| parse (798 files) | 0.67 GB |
| surface_build | 1.60 GB |
| surface_freeze | 2.23 GB |
| hir (798 modules) | 2.85 GB |
| end of hir, then crash | 8.64 GB peak |

HIR lowering of the 798-module closure grows RSS by about 7.2 MB per module,
monotonically (5.8 GB in total). That growth alone breaks the 6 GB owner rule for
any spec importing the compiler front-to-backend.

## Result on the fixed Stage 2 (2026-12-13)

The fixed Stage 2 was built from `d96a160e0ff` with `--full-bootstrap
--stop-after-stage2 --defer-stage2-compiler-tests --jobs=1`
(`VERDICT — DEFERRED ... exit=0`, 3728 s including a fresh seed build). Its sha256 is `23f794da428d19c2...`,
and this build copied the same bytes to its own `stage2-admitted` output path. It is a new binary. It is neither the 2026-12-11 `stage2-admitted/simple` used for the gdb backtrace nor the crashing `a37438b3...` build above.

- The open-range probe no longer crashes. It returns rc 1 with
  `Interpret error ...: open-ended range`, a separate interpreter gap:
  open-ended slicing is unsupported.
- `interpreter_mut_param_copyout_spec` no longer crashes. All 801 modules lower,
  the critical-alloc pass runs and reports `E-RT-HAL-014 ... ambiguous duplicate
  function identity` (a warning), and the `describe` starts. The first example then
  aborts the run (rc 1, 0/50 examples, so guards 93 and 99 cannot be observed):
  `Interpret error ...: struct field assignment through self is not written back to the caller`.
- **Next blocker (large, not fixed here):** the self-hosted HIR interpreter
  deliberately refuses a field write through `self` in a `me` method on a
  *struct* receiver, because it has no receiver copy-back
  (`src/compiler/70.backend/backend/interpreter_places.spl:582`, added by
  `3eb13bd1031`, pinned by `interpreter_backend_walker_slice4_spec.spl:61`).
  A staged probe (`staged.spl`: the spec's imports, with a print before and after
  each stage) prints `STAGE A start` and then hits the refusal inside
  `parse_full_frontend("fn main() -> i64: 7", ...)`, before parsing returns. So
  every example of this spec fails at its first step. The exact struct method was
  not pinned: each bisection run costs about 15 min and 9 GB. The parser state types
  (`Parser`, `Lexer`) are structs, while `HirLowering` and `Logger` are classes.
  A 12-line probe (`struct P` + `me set(v)`: `self.x = v`) reproduces the refusal on
  the fixed Stage 2. Fixing it means implementing `me` receiver copy-back, the
  receiver analogue of the mut-param copy-out in `call_hir_function`.
  Per the 2026-12-13 Fable ruling, this is now tracked as
  `backend_interp_me_struct_receiver_no_copy_back_2026-12-13`, which owns the full copy-out spec run on Stage 2. `backend_interp_mut_array_param_index_store_lost_2026-12-12` was closed on the direct spec.
- **RSS, fixed Stage 2, same spec, 20G cap:** phase starts were 0.35 / 0.96 / 1.93 /
  2.52 / 3.22 GB (source_closure / parse / surface_build / surface_freeze / hir).
  RSS was 8.81 GB at about 790 of 801 modules lowered, and the peak was **12.0 GB**
  (11,997,392 KiB). The last 3.2 GB came in about 30 s after HIR lowering ended,
  during the post-HIR passes and the start of interpretation. Wall time was 863 s,
  still double the 6 GB owner rule. Two terms remain unaddressed: about 7 MB per
  module during HIR lowering (5.6 GB), and the post-lowering jump (3.2 GB).

Evidence (durable): `~/.claude/handover/sub4-20261213/`. It holds `gdb_old_s2.log`,
`rss_old_imports.{log,rss}`, `s2new_copyout.{log,rss}`, `seed_spec_{red,green}.log`
and `s2build_005855.log`, the probe sources, the fixed binary `stage2_d96a160`, and
the prepared todo 1214 patch `todo1214_prepared.patch` (seed: xray 8/8,
alias 2/2, item4 11/11; not applied, since the Stage 2 gate is unmet).

### Direct probes on the fixed Stage 2 (no in-process compiler)

These probes run `<bin> run <file>` on standalone programs. Files are in the handover dir.

- `copyout_direct.spl` is the original bug repro plus the todo 1214 shapes. It
  prints `a=z,y b=3 d=9 live10=true m=1,0 g0=6 glen=4` on Stage 2, identical to the
  seed. Before the copy-out fix, Stage 2 printed `x,y` and `1`. The shapes are:
  nested `live[o][s] = true` through `mut [[bool]]`, and a recursive mut-array
  helper that pushes and index-stores.
- Snippets of guards 93/96/99 on Stage 2: g93 `r=5`, g96 `r=9`, g99 `hits=1`.
  The spec's assertions all hold. For g99, Stage 2 leaves `rows[0][0]=1`
  where the seed gives 9. That matches the documented design (an impure index
  place is not written back), and the spec does not assert it.
- The critical-alloc pass now completes and emits
  `E-RT-HAL-014 ... reaches 'compiler.hir.hir_types::new': ambiguous duplicate function identity (line 356)`.
  Here it is a warning; under the `critical` profile it would be an error. It is not
  investigated here.
