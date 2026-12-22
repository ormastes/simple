# Kernel-launch grammar has no `stream:` / `shared:` slot — 2026-08-25

Status: VERIFICATION_PENDING (P3) — 2026-12-22 PR #19459 (ff8f8da4291, head 5879c05c69b) landed grammar + AST + lowering + unit tests on both pure-Simple and Rust parsers; awaiting full Rust seed rebuild and CUDA hardware stream execution verification. Filed while porting
`examples/08_gpu/simple_cuda_example/20.cuda_intermediate/22.Streams_and_Async`
(clone of github.com/ormastes/simple_cuda_example) against the Rust seed.
Per the repo rule ("when a short, safe grammar ... fails ... record a concrete
bug/feature request instead of silently normalizing the workaround") the
module was rewritten to what the toolchain supports, and this record carries
the gap.

## What fails

`22.Streams_and_Async/main.spl` (upstream version) launched on a stream:

```simple
scale_kernel<<<grid: (grid_size, 1, 1), block: (block_size, 1, 1), stream: stream>>>(
    data_dev, scale, n
)
```

Exact diagnostic from `bin/simple run` (seed
`bin/release/x86_64-unknown-linux-gnu/simple`, 2026-08-25):

```
error: compile failed: parse: in ".../22.Streams_and_Async/main.spl": Unexpected token: expected TripleGt, found Comma
```

(The JIT lane reports the same text prefixed with `[INFO] JIT compilation
failed, falling back to interpreter: module load error: parse: ...`.)

## Where

- Parser: `src/compiler_rust/parser/src/expressions/postfix.rs:929`
  (`parse_kernel_launch`). It consumes `<<<`, an optional `grid:` label + expr,
  a comma, an optional `block:` label + expr, then **requires `>>>`**
  (`self.expect(&TokenKind::TripleGt)` at ~:955). There is no loop over
  labelled slots, so a third `, stream: s` (or `, shared: n`) is a hard parse
  error. `grid` is a keyword token (`TokenKind::Grid`); `block` is matched as
  a plain identifier.
- AST: `Expr::KernelLaunch { kernel, grid, block, args }` — no `stream` /
  `shared` fields.
- Interpreter: `src/compiler_rust/compiler/src/interpreter/expr/calls.rs:94`
  evaluates `Expr::KernelLaunch` to `Value::Nil` (documented no-op), so even
  the two-slot form never reaches a device under `bin/simple test` or
  `SIMPLE_EXECUTION_MODE=interpreter`.

## The gap is three layers deep, not one

A grammar fix alone could not work; every layer below it also lacks a stream:

| Layer | State |
|-------|-------|
| Grammar (`postfix.rs:929`) | `grid:` and `block:` only |
| Simple SFFI | `src/lib/nogc_sync_mut/cuda/sffi.spl:93` `rt_cuda_launch_kernel(module, func_name, gx,gy,gz, bx,by,bz, args_ptr)` — no stream, no shared-mem; the `io/cuda_sffi.spl:26` mirror declares a `shared_mem` slot and an `args:[i64]` array but that arity does not match the runtime (Gap B in the 2026-08-25 brief) |
| Runtime | `src/compiler_rust/runtime/src/cuda_runtime.rs:1240-1258` `CudaFunction::launch` passes `ptr::null_mut(), // default stream` to `cuLaunchKernel`; there are **no** `rt_cuda_stream_create/destroy/synchronize` symbols in the runtime (grep of `cuda_runtime.rs` and of the interpreter dispatch table `interpreter_extern/mod.rs` finds only `rt_cuda_event_*`), so `std.io.cuda_sffi.cuda_stream_create` is an unbacked extern |

## Proposed grammar

```
kernel_launch := expr '<<<' launch_slot (',' launch_slot)* '>>>' '(' args ')'
launch_slot   := ('grid' ':' expr)
               | ('block' ':' expr)
               | ('stream' ':' expr)      # default: 0 (legacy/default stream)
               | ('shared' ':' expr)      # dynamic shared-memory bytes, default 0
               | expr                     # positional, in the order grid, block, shared, stream
```

`grid` and `block` remain mandatory; `stream` and `shared` are optional and
order-independent when labelled. `Expr::KernelLaunch` gains
`stream: Option<Box<Expr>>` and `shared: Option<Box<Expr>>`. Positional order
mirrors CUDA's `<<<grid, block, sharedMem, stream>>>` so C++ readers are not
surprised.

## Unblock conditions

1. `postfix.rs` accepts the four labelled slots (+ AST fields, HIR lowering).
2. Runtime: `rt_cuda_stream_create() -> i64`, `rt_cuda_stream_destroy(i64)`,
   `rt_cuda_stream_synchronize(i64)`, and a launch entry taking
   `(shared_mem: u32, stream: i64)` — `cuLaunchKernel` already has both
   parameters at `cuda_runtime.rs:366-380`, only the wrapper hard-codes them.
3. Interpreter dispatch entries for the new externs, and the single
   `rt_cuda_launch_kernel` declaration reconciled between
   `cuda/sffi.spl:93` and `io/cuda_sffi.spl:26`.
4. Regression spec: `22.Streams_and_Async/spec.spl` gains a real two-stream
   overlap example once (1)-(3) land; until then the module runs on the
   default stream and uses `rt_cuda_event_*` for timing.

## Related

- `examples/08_gpu/simple_cuda_example/20.cuda_intermediate/22.Streams_and_Async/README.md`
- `.claude/rules/vcs.md` (unbacked-extern ratchet: adding stream externs to
  `src/lib` without runtime backing would trip
  `scripts/check/check-unbacked-extern-ratchet.shs`).

## Interim form (2026-08-25, plan E4 deferred)
Until the grammar gains `stream:`/`shared:` slots, express a stream launch through the API:
`cuda_launch_on(kfn, cfg, stream, shared_bytes, args)` (std.io cuda_sffi, plan row E2) — same
contract the slot would lower to (`rt_cuda_launch_kernel_ex`). The slot itself is deferred because
the self-hosted AST variant `KernelLaunch(Expr, Expr, Expr, [CallArg])` (`10.frontend/parser_types_expr.spl:406`)
is positional and every construction/match site would ripple.

## Addendum 2026-11-11 (lane ne13) — still LIVE; 2 of 3 gap layers now landed

**Layer state on release/1.0.0 (tip c8b6d0ebe90e):**

- Layers 2+3 (runtime + SFFI): LANDED. `rt_cuda_launch_kernel_ex(module,
  func_name, gx,gy,gz, bx,by,bz, shared_bytes, stream, args_ptr)` exists
  (`src/lib/nogc_sync_mut/cuda/sffi.spl:129`, `io/cuda_sffi.spl:57` mirror),
  and the interim API this doc prescribed is in the tree:
  `cuda_launch_on(kfn, config, stream, shared_bytes, args)` at
  `src/lib/nogc_sync_mut/io/cuda_sffi.spl:254` calling the `_ex` symbol;
  `nogc_async_mut/io/cuda_sffi.spl:14` also exports `CudaStream` /
  `cuda_stream_create`. The `shared_mem`/arity mismatch (old Gap B) is gone.
- Layer 1 (grammar): NOT LANDED. The AST variant is still
  `KernelLaunch(Expr, Expr, Expr, [CallArg])` (`10.frontend/parser_types_expr.spl:636`
  — comment "GPU kernel launch: kernel<<<grid, block>>>(args)"), no
  stream/shared fields; the generated visitor/semantic-value match arms still
  take 4 slots.

**Verification actually run** (seed-smoke, fresh seed 46fe8f6b6def,
`bin/simple.exe check` on probes under /tmp — parse-level, no device needed):

| probe | result |
|---|---|
| `k<<<grid: g, block: b, stream: s>>>(args)` (the doc's exact failing form) | **parse error** (`unexpected token in expression: < '<'` at the `<<<`) |
| `k<<<grid: g, block: b>>>(args)` (today's supported-labelled form) | **parse error** (same, first `<`) |
| `k<<<g, b>>>(args)` (positional) | parse reaches past `>>>` then errors: `<` is lexed as generic-args, `>>>` not a launch — launch syntax not recognised in expression position |

So the slot cannot be added by grammar tweak alone on this parser, and no
in-tree example uses `<<<` anymore (`examples/08_gpu/simple_cuda_example/` is
gone; only `cuda/basic.spl` remains, API-style). The stream-launch path today
is `cuda_launch_on`, as this doc's interim section prescribes.

**Why not fixed in this lane:** the slot change ripples through the generated
AST files (visitor, semantic-value encoder), HIR lowering, and every
`KernelLaunch` match site — a compiler-frontend feature, not P3 scope; and the
fully-supported path (`cuda_launch_on`) already covers the use case. Routed to
the compiler-frontend owner as a feature request.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE (confirmed)** — ne13: interim API + `_ex` runtime symbol landed; only the grammar slot remains — AST variant still KernelLaunch(Expr,Expr,Expr,[CallArg]) and probes show `<<<` is not even recognized in expression position, so it is a compiler-frontend feature (visitor/encoder/HIR ripple), routed to that owner. cuda_launch_on covers the use case.


---

## 2026-11-13 triage — lane live-p3-l2 (work/live-p3-l2-20261113, worktree lp2-wt, base origin/release/1.0.0 tip)

**Verdict: LIVE (deferred).** Layer state unchanged at this base: runtime + SFFI (`rt_cuda_launch_kernel_ex`, `cuda_launch_on`) landed; the grammar slot is still absent (positional `KernelLaunch(Expr, Expr, Expr, [CallArg])` AST variant, no labelled-slot loop in `postfix.rs`). The slot ripples through generated AST files, HIR lowering, and every match site — a compiler-frontend feature, with the supported `cuda_launch_on` path already covering the use case.

---

## 2026-12-22 fix landed (`work/carbon-l3-kernel-stream-20261222`) — grammar + AST + unit specs

**What landed:**
- **Pure-Simple frontend (`src/compiler/10.frontend/core/parser_expr.spl` + `src/compiler/10.frontend/_FlatAstBridge/convert_nodes.spl`):**
  - Added postfix `<<<...>>>(...)` recognition over adjacent `<`/`>` tokens (guarding `try_skip_ident_generic_args` against swallowing positional `k<<<g, b>>>(...)` and stopping `parse_comparison` / `parse_binary_from` at `>>>` while still allowing `>` and `>>` inside slot expressions).
  - `parse_kernel_launch_tail` parses comma-separated labelled slots (`grid:`, `block:`, optional `stream:`, optional `shared:` in any order) and CUDA-ordered positional slots (`<<<grid, block[, shared[, stream]]>>>`), rejecting unknown slot names, duplicate slots, positional-after-named slots, and missing required `grid`/`block` slots with clear diagnostics.
  - `_FlatAstBridge/convert_nodes.spl` lowers kernel launches to `ExprKind.KernelLaunch(kernel, grid, block, args)` (preserving optional `:stream` and `:shared` entries alongside call arguments without breaking the frozen 4-field `ExprKind.KernelLaunch` schema).
- **Rust parser + AST + lowering/interpreter (`src/compiler_rust/`):**
  - Extended `Expr::KernelLaunch` (`src/compiler_rust/parser/src/ast/nodes/core.rs`) with `stream: Option<Box<Expr>>` and `shared: Option<Box<Expr>>`.
  - Replaced the fixed 2-slot parser in `src/compiler_rust/parser/src/expressions/postfix.rs` with the matching labelled/positional loop (recognizing `TokenKind::Grid`, `TokenKind::Shared`, identifiers, and soft keywords before `:`) plus inline unit tests (`kernel_launch_slot_tests`).
  - Updated all 11 HIR/interpreter/driver/pipeline match sites to traverse `stream` and `shared`, and updated `eval_kernel_launch` (`calls.rs`) to evaluate and type-check `shared` (non-negative int byte count) and `stream` (non-negative int handle or `CudaStream`).
- **Focused unit specs:**
  - `test/01_unit/compiler/10.frontend/kernel_launch_stream_shared_slots_spec.spl` (8/8 passed via `SIMPLE_LIB=src`).
  - `cargo test -p simple-parser --lib kernel_launch_slot_tests` (3/3 passed).

**Why status remains `OPEN (P3)` (`verification_pending`):**
- Full cold `compiler_rust` seed binary rebuild (exceeds 4 GiB / 180 s lane budget) and live CUDA device execution proof of `<<<..., stream: ..., shared: ...>>>` remain pending before final closure.
