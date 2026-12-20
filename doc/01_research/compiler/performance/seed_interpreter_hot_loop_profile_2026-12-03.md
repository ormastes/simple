# Seed AST interpreter: hot-loop profile (2026-12-03)

Scope: the "raw interpreter" row of `doc/09_report/release_1_0_0_perf_benchmark_2026-11-30.md`
(`run_int_loop` 1020 ms, `run_fib` 1630 ms vs CPython 180 / 40 ms).

## Which interpreter produces the number

`scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs` runs the workloads
with `$SIMPLE_INTERP_BIN` = `bin/simple` and `SIMPLE_EXECUTION_MODE=interpret`. On this
host `bin/simple` is the **Rust seed** (`--version`: "Rust-built Simple binary is a
bootstrap seed only"), so the number is the seed's AST tree-walker
(`src/compiler_rust/compiler/src/interpreter*`), not the pure-Simple interpreter under
`src/compiler/95.interp`. Reproduced: int_loop 1.07 s, fib 1.79 s.

## Measurement method (perf/ptrace blocked)

- `SIMPLE_INTERP_PROFILE=1` histogram: int_loop = 22.0 M expression dispatches
  (Integer 8 M, Binary 8 M, Identifier 6 M); fib = 8.2 M dispatches, 1.03 M calls.
  ~45 ns per dispatch, ~2 us per fib call.
- Micro-variants of the loop (2 M iterations): `while i < N: i = i + 1` alone is
  0.65 s (325 ns/iteration for 6 expression nodes and one assignment);
  `s = (s*48271) % M` adds ~0.45 s.
- `gdb` stack sampling under a `timeout -s INT` (a child of gdb is traceable at
  `ptrace_scope=1`), release build with `CARGO_PROFILE_RELEASE_DEBUG=line-tables-only`,
  ~100 usable samples per workload.
- Shape fast paths: `exec_while` already recognises several benchmark-shaped loops
  (`try_exec_direct_int_while_loop`, ...). `s = s + 1` loops finish in 40 ms; the
  Park-Miller body (`%` of a product) matches none and takes the generic path.

## Findings

The generic path is flat: no single dominant cost.

| rank | cost | evidence |
|---|---|---|
| 1 | (approximate, ~50 gdb samples, many top frames unresolved) `exec_assignment` preamble is ~36% of the int_loop samples outside RHS evaluation. It re-assigns a frame var with two `String` allocations (`name.clone()` for `Env::insert`, then `key.clone()` for `dirty_names`) plus ~6 hash/thread-local probes (`contains_key`, `CONST_NAMES`, `IMMUTABLE_VARS`, `MODULE_GLOBALS`, `is_local`) | p_int inclusive samples: exec_assignment 33/50, its RHS eval 15/50 |
| 2 | Identifier read cascade (`MOVED_VARS`, `strict_mem`, owner-qualified, lazy-import, `env.get`, `is_local`, `live_owned_global`) before returning a clone | `literals.rs:287-390`; hash_one<String> is ~12% of fib samples |
| 3 | Per-call frame setup (fib): `bind_args`, env clone, `capture_node_scope_shadows`, expected-type TLS push, `__aarch64_ldadd8` Arc refcounts | ~2 us/call; flat across ~15 functions |
| - | `Int op Int`: the unit-deny / newtype-shape blocks run before `fast_int_binop`. Hoisting an `Int,Int` early-out was measured: **no gain** (0.75/0.61 vs 0.91/0.60 s on m00, within noise) and was dropped | experiment `new1` |

## Fix landed in this change

`CowEnv::insert_str(&str, Value)`: re-assignment of a name already in the frame overlay
skips both key allocations; absent names take the unchanged `insert` path. Used by
`exec_assignment` only. int_loop, script env (`SIMPLE_NO_JIT=1`), 5 alternating pairs on a shared aarch64 box: base 1.09-1.53 s (median 1.11) vs new 1.04-1.21 s (median 1.06), i.e. ~5% in the quietest batch and up to ~15% in loaded ones (an earlier batch: 1.24 -> 1.05 s). RSS unchanged (~23-35 MB). fib unchanged (no re-assignment in its body). Binaries: base `b007ffaa...51cf`, new `acc20163...ddddf` (sha256 prefixes/suffixes of the release seed builds). 33 cross-language suite workloads give identical stdout on both binaries; the 6 pre-existing `cargo test -p simple-compiler --lib value:: interpreter` failures are the same set on base and new. Equivalence is pinned by
`insert_str_matches_insert_for_every_declaration_state` (value_tests_nonlocal_overlay.rs).

## Next candidates (not done)

1. Identifier read: fold the 5 rarely-true guards into one frame-level "plain local" bit.
2. Call path (fib 2 us/call): reuse the callee `Env` allocation, avoid per-call
   `capture_node_scope_shadows` scans for blocks with no declarations.
3. Generic integer-expression loops fall off the shape fast paths; widening
   `try_exec_inline_int_expr_while_loop` to `%` of a product would close int_loop
   but is shape-matching, not interpretation speed.

## Side observation (pre-existing, unchanged)

A block-local `val x = ...` followed, after the block, by `x = x + 1` of an outer `var x`
fails on the seed with `cannot assign to const 'x'` (base and new binary alike): the
block-local `val` registers a frame-permanent const name. Not touched here; the spec
pins the loop-binder form instead.
