# Stage 2 binary segfaults compiling interpreter_mut_param_copyout_spec and exceeds 8 GiB

**Filed:** 2026-12-13 (todo 1214 Stage 2 verification attempt)
**Status:** closed (2026-12-13). The SIGSEGV is fixed in `d96a160e0ff`. The array-copy leak and the 709-module closure are fixed in `54a68ac094b`. The per-call `EvalContext` entry copy is fixed in `ab8573c6001`: on Stage 2 `76a9ee98c22e620a` xray passes 8/8 with a peak of 5,641,764-5,641,844 KiB (5.38 GiB), under the 6 GB rule (see "Per-call EvalContext copy" below).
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

## RSS root cause and fix (2026-12-13, lane sub4-s2-rss)

Measured on the fixed Stage 2 (`stage2_d96a160`, sha256 `23f794da428d19c2`),
`run` under `MemoryMax=10G`, VmRSS sampled every 2 s, per-module RSS from
`SIMPLE_MEM_SNAPSHOT_FILE`, glibc `mallinfo2` from an `LD_PRELOAD` sampler
thread. `uordblks` tracked RSS within a few percent, so the memory was live
allocations, not fragmentation. `heap_live_bytes` saw only about 12% of it,
because RuntimeValue allocations are untracked.

The xray spec (`macho_internal_linker_darwin_flags_xray_spec`) has two terms.
Neither fix alone gets it under 6 GB.

**1. The interpreter leaks one full array copy per element read and per index
store. This term is what kills the run.**
- RSS was 6.87 GB at `hir-complete`, and the first 3 examples passed. Example 4
  (`macho_hosted_image`) then grew `mallinfo` in-use from 5.1 GB to 13.6 GB
  within 5 s.
- A standalone copy of example 4 (192 modules, 1.5 GB at `hir-complete`)
  reached 10 GB inside `for index in 0..payload.len(): out[index] = payload[index]`.
  That loop runs 49,184 iterations over a 66,250-element image.
- Mechanism: native codegen copies an array when a `val`/`var` is bound from a
  place (`maybe_copy_array_value`, `mir_lowering_stmts.spl`). The runtime
  never frees the copy. Two interpreter sites did exactly that per element:
  `eval_index_expr` (`val ae: [Value] = arr_elems`) and the index store
  (`var updated: [Value] = elements`).
- Micro-probes on the old Stage 2, each storing 20,000 times into a
  20,000-element array:

  | probe | peak RSS |
  |---|---|
  | `out[i] = 1u8` | 3.82 GB |
  | `while` form | 4.23 GB |
  | `out[i] = src[i]` | 7.01 GB |
  | `[i64]` array | 3.78 GB |

  A native model of the read alone gave 3.2 GB for 20,000 reads.
- Fix (`interpreter_places.spl`, `env.spl`):
  - Element reads pass the payload to a parameter. Parameter binding does not
    copy.
  - `name[i] = v` on a plain local copies once, records the binding in
    `Environment.owned_arrays`, and writes later stores in place
    (`_interp_array_with`, which sets the element and returns the same array).
  - The entry is forgotten on any read of the name (`resolve_binding`,
    `lookup`, `read_at_scope`), on any rebind (`define`, `assign`,
    `store_binding`, `write_at_scope`), on a closure capture
    (`snapshot_locals`) and on a scope pop. So an alias never observes an
    in-place write.
  - The key is evaluated before the ownership check. Compound ops go in
    place only for Int operands.

**2. The linker spec loaded the whole compiler: 709 modules.** HIR lowering
grew RSS by about 6 MB per module, from 2.36 GB to 6.87 GB.
- `mold.spl`/`msvc.spl` imported `link.spl` only for `LinkConfig` and
  `LinkError`, and `link.spl` imports HM inference
  (`compiler.types.type_infer`). That chain goes through the `compiler.hir.hir`
  facade to all of `hir_lowering` and the frontend.
- `backend_types.spl` imported `mir_opt/mod.spl` (48 optimizer modules) only
  for `TargetOptContext`.
- Fix:
  - The types move to the leaf modules `linker/link_types.spl` and
    `mir_opt/target_opt_context.spl`. Their old homes re-export them.
  - 21 unused `use compiler.hir.hir_types.{Effect}` and
    `use compiler.traits.trait_impl.{ImplBlock}` imports are dropped.
- Effect: the xray closure fell from 709 to 296 modules, and `linker_wrapper`
  from 662 to 244. On the old binary, RSS at `hir-complete` fell from 6.87 GB
  to 2.25 GB. Since `run` reads these as source, no rebuild is needed.

Not addressed: the roughly 6 MB per module of HIR-lowering growth itself. In
`run` mode every non-entry module also takes `unstub_reparse`, which re-parses
it during HIR (since `0c3ed11d681`). Specs that import the compiler
front-to-back still exceed 6 GB, for example the 801-module copy-out spec.
Also found: on Stage 2, `push` mutates a shared array in place, where the seed
keeps value semantics. `var c = b; c.push(5)` also grows `b` on Stage 2 (seed: `b` unchanged).

### Result on the rebuilt Stage 2 (`54a68ac094b`)

Built with `bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2
--defer-stage2-compiler-tests --jobs=1` (`VERDICT — DEFERRED ... exit=0`). The
Stage 2 compile peaked near 1.08 GB. Binary sha256 `83e5326c1d9ba6ca...`, kept
at `~/.claude/handover/sub4-20261213/stage2_54a68ac`. Every run used
`MemoryMax=10G` and was run one at a time.

| run | old Stage 2 `23f794da` | new Stage 2 `83e5326c` |
|---|---|---|
| xray spec | killed at 10G after 3/8, 628 s | **8/8 ok, 147-153 s, peak 9,341,228-9,514,028 KiB (8.9-9.1 GiB) max RSS** |
| xray RSS at `hir-complete` | 6.87 GB | about 2.0 GB |
| `coff_macho_alias_subsection_prevention_spec` | 2/2, 31.6 s | 2/2, 29.7 s, 0.83 GB |
| `item4_linker_macho_dylib_spec` | 11/11, 75.3 s | 11/11, 39.1 s, 1.49 GB |
| 20,000 stores, `out[i] = 1u8` | 3.82 GB | 0.65 GB |
| 20,000 stores, `out[i] = src[i]` | 7.01 GB | 0.67 GB |
| 65,536 stores, `buf[i % 4096] = 1u8` | 4.07 GB, 8.5 s | 1.98 GB, 7.3 s |
| empty loop, 65,536 iterations | 1.22 GB | 1.22 GB (unchanged) |
| `interpreter_array_index_store_alias_direct_spec` | 8/8 | 8/8 |
| alias probe (`b=[9,2,3,4,5]`) | identical | identical |

On the seed, the xray, alias, item4, `linker_spec` and
`duplicate_backend_types_terminal` specs all pass after the import and leaf
refactor. Each interpreter spec scores the same as on the base (the two
pre-existing hotpath failures reproduce without this change), and the new
`interpreter_backend_index_store_owned_spec` passes 4/4.

**The 6 GB gate is still unmet: xray peaks at about 9.0 GiB, roughly 1 GiB under the 10G cap.** The third term is
general per-operation garbage on the no-free runtime:
- An empty `for` iteration (`x = x + 1`) allocates about 150 objects, roughly
  8.7 KB requested and 12 KB RSS. Old and new binaries are identical here.
- Each array element read or store adds about another 12 KB.
- `LD_PRELOAD` call-site attribution (`malloc`/`calloc`/`realloc` with
  `backtrace`, diffed against a one-iteration run) spreads the allocations over
  `exec_stmt` (47 per iteration), `exec_assign_stmt` (47), `eval_block_body`
  (26), `eval_expr`, `eval_for_bounded_range`, `run_loop_body_in_scope`,
  `Environment.lookup`, and 15 `enum_new_with_flags` per iteration. They include
  224–248 B struct copies, consistent with by-value `EvalContext`/`Result`
  copies. No single site holds a large share, so there is no cheap targeted
  rebuild.
- In xray, the hosted-image examples (4 and 5) spend most of their growth in
  byte-copy loops. `macho_hosted_sign` copies 16 pages × 4096 bytes element by
  element and alone grows RSS about 2 GB in the ex4 probe;
  `sha256_u8_fast_hex` itself is cheap (16 × 4 KB in 0.46 GB).

Remaining known gaps in the in-place store:
- Any read of the array forgets ownership, so `out[i] = out[i] + 1` and
  `while i < out.len(): out[i] = ...` still copy once per store. An element
  read or `.len()` could use `resolve_binding_peek`.
- Field targets (`self.buf[i] = v`) and nested targets (`rows[i][j] = v`) still
  copy.

Status: still open. Next steps:
- Free or reuse interpreter temporaries: per-iteration scope dicts and
  by-value `EvalContext` copies. Alternatively, give the no-free runtime
  reclamation.
- Re-run xray once that lands, then close todo 1214 (patch
  `todo1214_prepared.patch` is still unapplied).

#### Peak RSS: how it was measured (correction, 2026-12-13 Fable review)

An earlier draft said "peak 8.76 GB". That number came from VmRSS sampled every
2 s and missed the true peak. The figures above are the kernel's peak RSS, `%M`
of `/usr/bin/time` around `systemd-run --user --scope -p MemoryMax=10G
<stage2> run <spec>`, in KiB (1 GiB = 1,048,576 KiB). Fable's independent
re-run on `83e5326c` measured 8/8 in 150 s with a peak of 9,362,408 KiB
(8.93 GiB). Repeated runs of the same build vary by about 1-2%.

| xray on `83e5326c` | run 1 | run 2 |
|---|---|---|
| unpatched | 9,437,040 KiB, 153.5 s | 9,419,736 KiB, 149.4 s |
| with `todo1214_prepared.patch` | 9,514,028 KiB, 153.2 s | 9,341,228 KiB, 153.5 s |

Both pairs average about 9,428,000 KiB, so the patch does not move the peak
outside run-to-run noise.

#### Evaluation-order change: the index key is evaluated before the container

For `name[key] = v` where `name` is a plain variable, the in-place store
evaluates `key` before it reads `name`. It does this so a key that reads the
array forgets ownership before the ownership check. A key with side effects
can now observe a different order than before:

```
var g: [i64] = [1, 2, 3]
fn bump() -> i64:
    g = [7, 7, 7]
    0
...
g[0] = 5; g[1] = 6; g[2] = 9
g[bump()] = 1
# old Stage 2 23f794da: [1, 6, 9]  (read g first, wrote the stale copy back, dropping the rebind)
# new Stage 2 83e5326c: [1, 7, 7]
# seed:                  [7, 7, 7]  (writes into the pre-rebind array; seed sharing bug)
```

Fable accepted this, because the old order silently lost the rebind.
`interpreter_array_index_store_alias_direct_spec` ("keeps a rebind done by the
index key expression") pins the part that every engine agrees on: the rebind
survives (`tail=7,7 hits=1`). It fails on old Stage 2 and passes on new
Stage 2 and on the seed.

#### Related bugs filed from the same review

- `stage2_interp_push_aliases_shared_array_2026-12-13`: on Stage 2,
  `var c = b; c.push(5)` grows `b` too. Pre-existing.
- `stage2_interp_callee_global_index_store_hits_caller_local_2026-12-13`: a
  callee's store to a global lands in the caller's same-named local.
  Pre-existing, P1.
- `seed_shares_stored_arrays_value_semantics_2026-12-13`: the seed shares
  arrays stored into struct fields, arrays, dicts, `Some(..)`, `last = a` and
  `w[j] = r`.

#### Todo 1214 gate (2026-12-13, on `83e5326c`, one run at a time, MemoryMax=10G)

Results with `todo1214_prepared.patch` applied:

| spec | Stage 2 | seed |
|---|---|---|
| xray | 8/8, peak as tabulated above | 8/8 |
| `coff_macho_alias_subsection_prevention_spec` | 2/2, 31.8 s, 966,100 KiB | 2/2 |
| `item4_linker_macho_dylib_spec` | 11/11, 39.8 s, 1,541,932 KiB | 11/11 |

The patch moves stores onto `mut` array parameters, which the in-place path
does not cover. Fable measured 20,000 stores through a `mut` parameter at
1.83 GB, against 0.65 GB for the same stores into a local. In xray that does
not raise the peak (see the table above), so the patch is committed and
todo 1214 is closed.

## Per-call EvalContext copy (2026-12-13, lane sub4-s2-leak)

**Attribution** (Stage 2 `83e5326c`, `LD_PRELOAD` malloc call sites, an empty
`for` loop of 65,536 iterations minus a 1-iteration run): 151 allocations and
8,720 B per iteration. Classified by where the direct `rt_alloc` site sits in
the disassembly, 99 allocations (6,896 B) come from function *prologues* and
52 from bodies (15 of those are `Result`/`Option` enum boxes).

**Why.** Every interpreter method takes `ctx: EvalContext` by value, and
`EvalContext` was a `struct`. MIR lowering gives a plain by-value struct
parameter a private entry copy (Bug #167, `copy_struct_value_recursive` in
`function_lowering.spl`), and that copy recurses into nested value structs.
The `exec_stmt` prologue allocates a 224 B `EvalContext` (28 words), a 248 B
`HirModule` shell, the `Environment` shell, and 8-16 B `ObjectStore` /
`RefStore` / field boxes. The site-J free-on-exit plan
(`rsf_param_copy_exit_plan_v1`) does not apply, because `ctx` is lent to
callees and `ctx.env` takes `me` calls. Nothing frees these copies on the
no-free runtime, so every interpreted statement and expression leaked about
640 B of malloc chunks per call.

**Fix (`ab8573c6001`, `env.spl`).** `EvalContext` is now a `class`, so a
`ctx` parameter is a plain reference with no entry copy. The change is safe
for three reasons:
- Nothing writes a field of an `EvalContext` after construction. A grep for
  `ctx.<field> =` across the backend finds none.
- The interpreter already treats the environment as one shared store. Scope,
  object and ref arrays were shared by handle across the copies.
- `Environment` itself stays a `struct`. Its `me` methods run on the single
  shared shell instead of a per-call copy, so `push_scope`'s
  `self.scopes = ...` is now seen by every caller. It already was in effect,
  because `push` grows the shared array in place.

Results, every run under `MemoryMax=10G`, one at a time, `%M` from
`/usr/bin/time`:

| run | Stage 2 `83e5326c` (`54a68ac`) | Stage 2 `76a9ee98` (`ab8573c`) |
|---|---|---|
| xray spec | 8/8, 147-153 s, 9,419,736-9,437,040 KiB | **8/8, 131.8 / 140.3 s, 5,641,764 / 5,641,844 KiB (5.38 GiB)** |
| `coff_macho_alias_subsection_prevention_spec` | 2/2, 29.7 s | 2/2, 35.3 s, 834,428 KiB |
| `item4_linker_macho_dylib_spec` | 11/11, 39.1 s | 11/11, 42.8 s, 1,143,616 KiB |
| `interpreter_array_index_store_alias_direct_spec` | 8/8 | 9/9, 983,360 KiB |
| `interpreter_mut_param_copyout_direct_spec` | n/a | 2/2, 834,764 KiB |
| empty loop, 65,536 iterations (A/B, same session) | 8.83 s, 1,223,136 KiB | 8.16 s, 724,100 KiB |
| `pagecopy` (16 x 4096 element copies, A/B) | 12.02 s, 2,128,524 KiB | 9.72 s, 1,129,240 KiB |

The first run of the new binary on the empty loop took 37.6 s at the same RSS,
because the cache was cold. Repeat runs took 8.2 s. The Stage 2 build
(`bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2
--defer-stage2-compiler-tests --jobs=1`, `VERDICT — DEFERRED ... exit=0`) took
3,542 s and peaked at 3,950,380 KiB.

Seed (`bin/local/simple` `54d7f96f`): the xray, alias and item4 specs and the
two direct specs pass. Of the 44 `interpreter_*_spec` files, 35 pass. The 9
that fail (`hotpath_perf`, `binary_file_abi`, `process_governor_abi`,
`sweep_multipliers`, `tier2_abi_and_object_dispatch`,
`process_piped_split_abi`, `walker_slice2`, `dict_typed_keys`,
`tier1_behavior`) show the same failing examples on the unchanged base. Logs are in
`~/.claude/handover/sub4-20261213/leak_seed_base/` (base) and
`leak_seed_change/` (with the change).

Not covered by this fix:
- Specs that import the whole compiler still break the 6 GB rule on Stage 2
  `76a9ee98`. The title spec, `interpreter_mut_param_copyout_spec`, lowers
  802/802 modules and peaks at 10,498,768 KiB (919 s, rc 1, 0/50).
  `interpreter_backend_index_store_owned_spec` peaks at 10,506,780 KiB.
  Both then stop on the `me` struct-receiver refusal
  (`backend_interp_me_struct_receiver_no_copy_back_2026-12-13`). The
  residual is the roughly 7 MB-per-module HIR-lowering term described above,
  and it is tracked, open, as
  `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13`.
  `hir_phase_rss_slope_retained_bodies_2026-11-19` does not cover it, because
  that fix targets the `native-build` MIR-shard path, not `run`.
- The remaining per-iteration garbage: `HirExpr`/`HirStmt`/`Span` parameter
  entry copies, the 8 B `InterpreterBackendImpl` `self` copy, and `Result` enum
  boxes.

Logs and binary: `~/.claude/handover/sub4-20261213/stage2_ab8573c`,
`leak_s2_summary.txt`, `leak_s2_xray_run{1,2}.log`,
`s2build_leak_062729.log`.

close_evidence reproducer=test/01_unit/compiler/backend/macho_internal_linker_darwin_flags_xray_spec.spl prevention=test/01_unit/compiler/backend/interpreter_array_index_store_alias_direct_spec.spl stage2=76a9ee98c22e620a peak_kib=5641844 limit=6GB
