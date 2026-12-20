# MIR expression dispatch: profile and optimization admission

Source: release/1.0.0 revision 0e6157c2429f55c5a0fa2b5c4bc877c7e9ece2a6.

This is a measured-source-size **proxy**, not a timed slow-file rank. The pinned
`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl` contains 682,574 UTF-8
bytes, 11,019 lines and approximately 218 fn/me definitions. `lower_expr_impl`
spans 2,134 lines. The file is a hot compiler owner: expression lowering runs
recursively for every expression. The retained RC73 compiler accepted syntax
for this file; the command subsequently failed the sparse-worktree hygiene
gate (exit 1, 78.622 s elapsed). This is not evidence of per-file compile time.

## Candidate to measure

`lower_expr_impl` constructs a nil HIR expression and empty span before every
dispatch. Its per-kind discriminant guards construct exemplars for Binary, If,
IfChain, Field, Cast, ConvertCall, Call, NamedVar, Block, Return, Index, Var and a
second NamedVar guard before the fallback match. Early returns skip later
guards, so do not multiply the static site count by the expression count.
Each construction/lookup is actual compiler work; the guarded payload decode
must remain because the existing bootstrap transport misbindings are real.

Host compiler discriminants are only stable across the same compiler process
(`compiler.common.value_access.compiler_value_discriminant`). Do not substitute
target-program enum metadata, hard-coded name hashes, or an unsynchronized
global cache. A safe cache requires a scalar-only per-worker/lowering owner,
validated constructor/lifetime and concurrency behavior across bootstrap
generations. The exact MirLowering layout has existing constraints; coordinate
with its owner before introducing any new field. This plan intentionally does
not change that layout.

## Reproducible case and recipe

The proposed SSpec is retained in the isolated worktree at tree 75250ca0dd6; it is not part of this release documentation patch because the retained runner did not reach its assertions. Admit and review the test with the current-source runner before landing it.

`test/01_unit/compiler/mir/expr_dispatch_mixed_profile_spec.spl` uses the actual
frontend/HIR/MIR lowering owners on the same record field, safe array index,
binary, call, and conditional expression shape at 1, 4, and 16 instances. It
verifies the generated function and operation census, no lowering errors, and
the actual named fatal payload-diagnostic owner. The latter is not a fabricated
invalid runtime handle or a full corrupted-payload injection.

1. Use an admitted current-source compiler and isolated worktree at the exact
   tested revision; log compiler executable digest, source tree ID, flags,
   backend, profile, worker count, and cache scope.
2. Run the modern SSpec runner against
   `test/01_unit/compiler/mir/expr_dispatch_mixed_profile_spec.spl` in interpreter
   and compiled modes where supported. Record test result counts. Do not
   relabel a seed/interpreter fallback as a native result.
3. For phase timing, use the current per-file profiler collector, with profiling
   enabled only in diagnostic runs. For each size, attribute source generation
   separately from frontend, HIR and MIR (not the whole test launch to MIR).
   Preserve file/request and worker identity; record cache misses/hits
   separately. Fresh isolated project caches and shared already-built runtime
   objects are distinct from fully cold compiler setup.
4. In diagnostic builds only, count lower_expr_impl invocations and each
   discriminant-exemplar evaluation at the construction site, plus allocator
   requested bytes and peak. Do not infer allocations from source counts.
   Distinguish the one-shot debug discriminant table from hot guards. If the
   actual allocation observer is unavailable, report the metric unavailable.
5. Repeat the same source shape at the three sizes, interleave baseline and
   candidate process replicates, retain raw counts/timings and peak memory.
   Compare emitted MIR/diagnostics and native output for positive and negative
   seed values after any optimization; safe index behavior must remain.
6. Keep both single-worker and multi-worker/lifetime controls. Check distinct
   compile sessions, initialization order, failed payload reports and no
   reference retention. The shared profile collector should rank comparable
   per-file phase durations only; overlapped wall times are not additive.

Admission requires actual correctness and measurable elapsed/peak benefit,
with no weakened bound checks, no hidden fallback, and no speculative file
splitting just to shrink a proxy. Full current compiler rebuild and cross-target
qualification remain deferred by user request, so the added SSpec is presently
unqualified and this candidate remains open.

## Retained runner attempt

RC73 "check --syntax-only" refused the SSpec command-block file as expected
(E-SSPEC-CHECK). The prescribed interpreter test route discovered one file,
passed coverage-target discovery, and reported 0 passed / 1 failed (child
exit 1), then exceeded the bounded 75-second controller limit during
shutdown. The sparse worktree does not contain the compiler/library import
closure, and the retained RC73 executable predates this source revision.
No assertion result can qualify this fixture. Raw diagnostic:
C:/dev/wt-perf/expr_dispatch_mixed_profile_rc73.log (local retained evidence).
