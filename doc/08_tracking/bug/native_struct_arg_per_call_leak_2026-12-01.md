# Native: every call with a struct parameter allocates a copy that is never freed

- **Id:** native_struct_arg_per_call_leak_2026-12-01
- **Severity:** P2 (unbounded RSS growth in hot loops; no wrong values)
- **Status:** partially fixed (2026-12-01, Lane M): read-only leaf callees
  no longer copy. Callees that are not read-only leaves still leak (see
  "Remaining" below). Worked around in the spl fp memo (#13234).
- **Observed:** 2026-12-01, Linux aarch64, perf wave Lane G
- **Binary:** pure-Simple Stage 2 `da29f6b234079e53` (release/1.0.0
  `e31b8472cb2`), `native-build --mode one-binary --runtime-bundle
  core-c-bootstrap --backend llvm --opt-level=0`. Not measured on the seed's
  own native lane or with the interpreter. The interpreter frees values, so
  `simple test` cannot show the cost.
- **Not a duplicate of:**
  - `2026-11-24_native_struct_array_field_read_leaks_copy.md`, which covers
    reading an array field;
  - `for_loop_struct_copy_per_iteration_alloc_2026-11-05.md`, which covers
    the for-loop element binding;
  - the lib wiki's boxed-return trap, which covers returned
    Result/Option/structs.

  This record covers a struct passed as an argument.

## Reproducer (`build/lane_g/structarg.spl` in the Lane G worktree)

```simple
extern fn rt_process_rss_kib() -> i64

struct Memo:
    root: text
    content: text
    ref_ns: i64
    length: i64
    body_start: i64
    count: i64

fn by_struct(m: Memo, i: i64) -> i64:
    m.length + i

fn by_scalars(content: text, length: i64, i: i64) -> i64:
    length + i

fn main():
    val m = Memo(root: "src/lib", content: "x".repeat(1000), ref_ns: 1, length: 1000, body_start: 0, count: 1)
    val n = 100000
    var acc = 0
    val r0 = rt_process_rss_kib()
    var i = 0
    while i < n:
        acc = acc + by_scalars(m.content, m.length, i)
        i = i + 1
    val r1 = rt_process_rss_kib()
    i = 0
    while i < n:
        acc = acc + by_struct(m, i)
        i = i + 1
    val r2 = rt_process_rss_kib()
    print "scalars: {(r1 - r0) * 1024 / n} B/call  struct: {(r2 - r1) * 1024 / n} B/call  calls={n} acc={acc}"
```

Output:

```
scalars: 0 B/call  struct: 105 B/call  calls=100000 acc=10199900000
```

`objdump -d` of the callee `by_struct` shows one `bl rt_alloc` and nothing
that frees it. The callee copies its struct parameter on entry (value
semantics), and the copy is never reclaimed. `by_scalars` makes no runtime
calls.

## Effect in the compiler

The spl fp memo lookups took a `SplFpMemoV1` argument, with 2 text and 4 i64
fields. In a native probe over `src/lib` (10,015 files):

| step | RSS added |
|---|---|
| lookup (`find` + `next_row`) | +1.75 MB |
| lookup + distrust | +4.2 MB |
| the same with text+length arguments | 0 KB |

Any per-file or per-row helper that takes a struct by value grows RSS
linearly with the input in the deployed compiler.

## Workaround

Pass the fields the callee needs as scalars (`content: text, n: i64, ...`)
instead of the struct, and keep the struct only at the load boundary. This is
done in `src/compiler/80.driver/driver_build/spl_tree_fp_memo_v1.spl`
(`spl_fp_memo_find_v1`, `spl_fp_memo_next_row_v1`, `spl_fp_memo_distrust_v1`,
`spl_fp_memo_digest_v1`).

## Fix direction

Do not copy an immutable (`val`) struct parameter that the callee never
mutates or lets escape. Otherwise, free the entry copy at function exit. The
copy is emitted on the callee side, so the parameter-binding copy in MIR
lowering is the place to look. Keeping value semantics for mutated parameters
is required.

## Fix (2026-12-01, Lane M): read-only leaf elision

Reproduced on the Rust seed's own native lane too (`compile --native`,
seed `f43f68c218e`): 105 B/call, the same as Stage 2.

Both MIR lowerers now skip the entry copy when it cannot be observed:

- seed: `struct_param_is_read_only_leaf` in
  `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`, gating
  `copy_param_if_value_type` in `lower_function`;
- pure-Simple twin: `struct_param_read_only_leaf_v1` in
  `src/compiler/50.mir/_MirLowering/function_lowering.spl`, which routes the
  parameter into the existing direct-bind arm used for `me` / `mut` / strict
  short params.

The gate is a whitelist walk over the body. It passes only when every use of
the parameter is the root of a field-read chain ending in a scalar, text or
array (never a deep-copied nested struct or trait value), stores go only to a
plain local or an index into one, and the body runs no user code (no call,
closure, user method, interpolation, `for`, match, generator or actor form,
and no operator, index or cast on a non-builtin operand, since those can
dispatch to a user dunder; the twin resolves untyped body operands through
the symbol table or their own `val`/`var` binding and fails closed otherwise).
The last rule matters: with the copy elided, a call that writes the caller's
original (a global, a class field passed in) would become visible to the
callee. A `mut` sibling parameter or a `me` receiver disables the elision,
because `f(x, x)` aliases.

Measured (seed, `compile --native`, aarch64):

| binary | struct B/call |
|---|---|
| base seed (`578504a07f5`, sha256 `32c371157ce68cd5`) | 105 |
| fixed seed (sha256 `6ea08d8414a02a29`) | 0 |

The 17 cross-language workloads compile to byte-identical native binaries
with and without the fix (none passes a struct to a leaf), so their checksums
are identical and their time/RSS differences across 5 alternating runs are
host noise (load average ~60). No `peer_ratio_budgets` row moved.

Tests: `src/compiler_rust/compiler/tests/class_identity_kind_propagation.rs`
(1 elision test, 9 keeps-copy negatives; forcing the gate off fails the
elision test; forcing it on failed 9 tests (measured before the user-type
operator negative was added): 7 negatives plus the 2 existing
site-J copy tests; `binds_param` and `mut_sibling` keep their copy through
other paths and do not discriminate the gate) and
`test/01_unit/compiler/50.mir/struct_param_read_only_leaf_elision_spec.spl`
(red with the gate forced off). A native value-semantics probe (returned,
appended, nested, recursive, generic, global-mutating callees, and a callee
that writes `m.length`/`m.inner.v` on its non-`mut` param, which native
compile accepts) printed the same output on the base and fixed seeds; the
caller's struct is unchanged after the mutating call.

Stage 2 rebuilt from the fixed tree (`bootstrap-from-scratch.sh
--full-bootstrap --stop-after-stage2`, Stage 2 sha256 `980de90e2f98c65b`;
bootstrap sanity and the struct receiver/runtime capability proof passed),
then measured with the record's own command (`native-build --mode one-binary
--runtime-bundle core-c-bootstrap --backend llvm --opt-level=0`):
`struct: 0 B/call` (was 105 on Stage 2 `da29f6b234079e53`). The
value-semantics probe printed exactly the seed's output on Stage 2.

## Remaining

- A callee that is not a read-only leaf still copies on entry and never frees
  the copy (seed `copy_param_if_value_type`, `lowering_core.rs`; twin
  `copy_struct_value_recursive` call in `function_lowering.spl`, Named arm).
  Fix direction 2 still applies: free the copy at every exit unless it
  escapes. Traps: the seed's `AggregateCopy` returns its SOURCE unchanged for
  an invalid handle (`compile_aggregate_copy`,
  `codegen/instr/closures_structs.rs`), so the free must be guarded with
  `copy != incoming`; `MirInst::Drop` emits `rt_rc_release`, not `rt_free`;
  and nested `deep_fields` blocks are separate allocations.
- Pre-existing, unrelated: `fn gen<T>(x: T) -> T: x` returns an ALIAS of a
  struct argument in seed native builds (`val g = gen(a); a.length = 11`
  makes `g.length` 11). Same on the base seed.
