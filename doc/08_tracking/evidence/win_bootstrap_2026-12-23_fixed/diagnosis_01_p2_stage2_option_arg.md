# fx16 diagnosis 01 — P2 stage-2 failure on FIXED sources: single-file E-OPTION-ARG (2026-12-23)

## Capture

- Run: fx16 primary driver (pid 976, launched 14:07:32 KST), P2 rc=1 at
  **14:54:51 KST** (~47 min; seed cargo build consumed the first ~18 min,
  stage-2 native build the rest).
- Stage: **stage2** (native-build of the compiler tree by the Rust seed —
  stage2-native-build.log head: `E-SEED-NATIVE-BUILD-MODE-DYNLOAD-UNSUPPORTED:
  --mode 'dynload' is not implemented by the Rust seed ...`; the executing
  binary self-identifies as `WARNING: this Rust-built Simple binary is a
  bootstrap seed only`).
- Aggregate: `[native-build] compiled=1837 reused=0 failed=1` (full rebuild;
  1837 > fx10's 1833 because the tree grew between 08dbcff71e5 and 38b17c1fc9b).
- The single failure:
  `src/compiler/80.driver/driver_aot_native_output.spl` —
  `error[E1003] E-OPTION-ARG: argument 2 of 'native_direct_dependency_facts_v1'
  expected 'ModuleSurfacesByName', found 'ModuleSurfacesByName?' without a
  presence guard`.
- Site (source, pinned tree == /d/wb worktree, lines ~369-374):
  `elif ctx.module_surfaces.?:` → `val surfaces = ctx.module_surfaces ??
  ModuleSurfacesByName.empty()` → `native_direct_dependency_facts_v1(
  module_name, surfaces, ctx.sources)`.

## The presence-facts fix (8eff1ec51b8) is NOT the direct cause

Stage 2 is executed by the **Rust seed**, whose frontend is a separate Rust
implementation (`narrowed_option_views` / `presence_guarded` in
`src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`) — the SPL narrowing
scoping changed by 8eff1ec51b8 (`src/compiler/35.semantics/narrowing.spl`,
`src/compiler/30.types/type_infer/inference_control.spl`) only executes in
pure-Simple-compiled compilers, i.e. from stage 3 (P3a) onward. The fix is
therefore exonerated at stage-2 granularity; it remains unverified at P3a
(the run never got there).

## What did NOT change (both sides byte-identical across 08dbcff71e5..38b17c1fc9b)

- `driver_aot_native_output.spl` itself (`git diff` empty).
- The seed's E-OPTION-ARG emitter `check_optional_binding_argument`
  (`hir/lower/expr/calls.rs`) — fires when an argument is an immutable local
  whose type is exactly `T?` = `optional_inner(param)`, not presence-guarded,
  not a narrowed view payload.
- The seed's coalesce lowering `lower_coalesce`
  (`hir/lower/expr/control.rs`) — for a struct-typed `T?` subject the result
  type stays `Pointer(T?)`, i.e. the seed types `val surfaces = opt ?? d` as
  `T?`; the acceptance of this idiom therefore depends on the surrounding
  FunctionContext (guarded/view state), not on the `??` arm.

## In-range seed deltas (82 rust files; none touches the static typecheck path above)

- `fd105bdeeb9` + merge `d015a42ec3a` — closure-entry global refresh
  (interpreter execution: `publish_before_block_clone`,
  `refresh_live_bound_globals`, `CowEnv::refreshed_globals` reseed in
  `value.rs`, `mark_nodes_locals` visibility). Runtime semantics, not
  native-build lowering.
- bool-slot `ExistsCheck` lowering arms (`stmt_lowering.rs`, `collections.rs`)
  — fire only when the target slot is `bool`.
- `codegen/llvm/functions.rs` (+159), `pipeline/native_project/tools.rs`
  (+116), `interpreter_extern/{posix_abi,math,file_io,crypto}.rs` — codegen /
  pipeline / extern plumbing, downstream of or unrelated to HIR argument
  checking.

## Minimal repro attempt — does NOT reproduce

`simple run` (JIT; the seed refuses `check`/`native-build` for pure-Simple
tools) on a 24-line single-module file with the exact idiom — `struct Ctx {
module_surfaces: Surfs? ... }`, `if ...: return`, `elif ctx.module_surfaces.?:`,
`val surfaces = ctx.module_surfaces ?? mk_surfs()`, pass `surfaces` to a
non-optional parameter — **compiles and runs clean (prints 7)** under the
failing pinned tree's own seed. The trigger needs more context than the bare
idiom (suspects: the real cross-module `ModuleSurfacesByName` type identity,
or FunctionContext state accumulated earlier in this 2000-line function).

## Verdict + follow-up

Two live hypotheses, ranked:

1. **Seed-side nondeterministic typecheck** (leading): identical code on both
   sides of the window, no in-range delta on the static path, and the
   checker's outcome depends on per-process context (Rust `HashMap`
   RandomState iteration is a plausible order-dependence source in type
   registration). Same class as the fx11/fx15 stage-3 nondeterminism, but in
   the seed's native-build lowering.
2. **Deterministic in-window seed regression** via an indirect path not
   identified in-lane.

Decisive experiment launched in-lane: **P2 retry** (fx16 retry driver, bash
pid 1038, 15:09:44 KST, `/d/tmp/fx16/driver_retry.sh`, logs
`p2_retry.log`/`p3_retry.log`, same pinned tree, caches preserved) —
- retry PASS -> hypothesis 1 (nondeterminism; relaunch the chain and watch);
- retry FAIL, same single file -> hypothesis 2 (bisect the seed build at
  `08dbcff71e5..38b17c1fc9b` intermediates: `8eff1ec51b8`, `f68886d1a32`,
  `d015a42ec3a`, `8d0b4316949`, `9cea57ba1a1`).

Either way the stage-2 admission gate worked as designed: the failure was
caught in 47 minutes with one file and one error, fully captured.
