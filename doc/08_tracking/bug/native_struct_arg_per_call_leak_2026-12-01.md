# Native: every call with a struct parameter allocates a copy that is never freed

- **Id:** native_struct_arg_per_call_leak_2026-12-01
- **Severity:** P2 (unbounded RSS growth in hot loops; no wrong values)
- **Status:** fixed in pure-Simple twin (AOT LLVM) and seed (2026-12-02): read-only leaf
  callees no longer copy; non-escaping struct parameter copies are freed on exit
  (seed #13383; pure-Simple twin Lane Y / #13560, AOT LLVM); returned structs
  dropped or only field-read by the caller are freed (seed Lane T / #13447;
  pure-Simple twin Lane M1, AOT LLVM). Result/Option wrapped returns (#W)
  remain seed-only (see "Remaining"). Worked around in the spl fp memo (#13234).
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

## Fix (2026-12-01, Lane M part 2): seed frees a non-escaping copy on exit

When the seed still makes the entry copy (the callee runs user code or
writes the parameter), it now frees the copy's OUTER block before every
`return` if the parameter does not escape:

- Escape scan: `struct_param_copy_escapes`
  (`src/compiler_rust/compiler/src/mir/lower/array_move.rs`). The copy is
  freed only when every mention of the parameter is the root of a pure
  `FieldAccess` chain. These all count as escapes: a bare mention (returned,
  bound, passed, method receiver, array element, `for` pattern), any mention
  inside a lambda, generator, future or actor body, any `yield`/`await` in
  the body, and any mention under `Ref`, `Deref`, `PointerNew` or `Cast`. The
  statement match is exhaustive, so a new `HirStmt` variant fails to compile
  rather than passing silently.
- Free: `emit_param_copy_frees` (`lowering_core.rs`). It runs after body
  lowering and rewrites every block whose terminator is `Return`, which
  covers early returns and `?` exits. Each rewritten block branches on
  `copy != incoming`, untags the pointer (`& !7`), calls `rt_free`, then
  returns. Nested `deep_fields` blocks are not freed, because a field read
  may have handed one out; only the outer block (one `rt_alloc`) is
  released.

Evidence (seed, `compile --native`, cranelift, aarch64):

| | base `2b4cc792de4` | fixed |
|---|---|---|
| non-leaf callee (early return + tail) | 106 B/call | 0 B/call |
| mutating callee (`m.length = ...`) | 105 B/call | 0 B/call |

The same numbers hold at `--opt-level aggressive`. A value-semantics probe
with allocation churn between each read and its print (mutating callees,
early returns, recursion, returned nested struct, returned text and array
fields, a field pushed into a global, a global mutated while its copy is
read) prints byte-identical output on the base and fixed seeds. The
seed has no `llvm` feature on this host, so the LLVM backend was not
exercised by the seed.

## Fix (2026-12-01, Lane T): seed frees a returned struct the caller drops

A struct a function returned was never freed either: `fn relay(x: Memo) ->
Memo: x` called 1M times retained 73 MB (the site-J copy escapes by being
returned, so the free-on-exit above cannot release it). The CALLER now frees
the returned block's OUTER allocation in two shapes:

- (a) a call statement whose value nothing reads. Lowering tracks a list's
  value lexically in `last_expr_value`, and the seed accepts
  `fn f() -> Memo: make(5); x = 3` and RETURNS `make(5)`, so "not the tail"
  is not enough: the call must be followed in its list by an `Expr` or
  `return`, or sit in a list whose value is dead (an `if`/loop body whose
  enclosing chain reaches such a statement, or a void function's body).
  Block-expression lists get no inherited deadness. After the free,
  `last_expr_value` is cleared;
- (b) `val r = f(..)` where every other mention of `r` is the root of a pure
  `FieldAccess` chain (escape scan `local_escapes_except`, the site-J scan
  generalized with an exempt `Let`) and lies after the `Let` in the same
  statement list (S1's mention-count equality: total mentions == 1 + mentions
  in `list[i+1..]`; a mention before the `Let` in a loop body, after the
  list, or in the initializer is rejected -- HIR already rejects all three
  shapes as use-before-declaration, the guard is defence in depth). `r` is freed when its declaring list
  falls through and before every `return` lexically after the `Let` in that
  list; `break`/`continue` edges leak, never double free. A function with
  `defer` or suspension frees nothing (deferred code runs after list end).

The free is emitted only after a direct call that lowered through the plain
call arm into exactly the stored register (`last_plain_call`), and is guarded
at runtime by `(v & 7) == 1` before `rt_free(v & !7)`.

Fresh vs alias. `Return` lowering makes no copy, so a callee that returns a
global, a field, an array element, a `mut` parameter, or a stored or
reassigned parameter hands back storage someone else holds. The callee-side
summary `compute_fresh_struct_returns`
(`src/compiler_rust/compiler/src/mir/lower/returned_struct_free.rs`) admits a
function only when every co-compiled definition is a plain non-generic free
function (S2 summary eligibility, no `self`, not a `$dupN` overload, module
without AOP advice) whose every result leaf (`return_leaves`) is:

- a struct literal of the return type;
- a local bound by exactly one `Let` to such a literal, with only field-chain
  mentions otherwise; or
- a non-`mut` parameter that keeps its site-J entry copy, with only field-chain
  mentions otherwise and never assigned. `site_j_keeps_entry_copy`
  (`lowering_core.rs`) is now the ONE predicate both the entry copy and this
  proof read, so widening the #13342 elision moves the proof with it; a bare
  `return x` already defeats the elision. When the copy's source is nil or not
  a heap handle, `AggregateCopy` returns the source unchanged, and the runtime
  tag guard skips the free.

The value-struct gate is `copies_as_value_struct` (the same gate
`copy_if_value_type` now calls). Only the outer block is freed: a field read
may have handed out a nested block, text or array.

Not handled (recorded, left leaking): a call as a result leaf (no transitive
freshness), generic callees (#13438 copies at the call site; not admitted),
methods, closures, a tail statement-level `if` (`return_leaves` declines it),
`Result`/`Option` wrappers (the struct is extracted and bound, so the payload
escapes the wrapper; `descriptor_stat_snapshot_v1` is unchanged at 299 B/call
on both seeds, identical binary; handled since, see the Lane W section
below), and nested blocks of a freed struct.

Evidence (seed, `compile --native`, cranelift, aarch64, 1M calls, base
`5a9149b3b3d82fb0` -> fixed `62e239f9a7c79682`, sha256 prefixes):

| probe | base | fixed |
|---|---|---|
| Lane Q shape `val r = relay(a); acc += r.length` (`Memo{length}`) | 65 B/call, 73.4 MB max RSS, 0.18 s | 0 B/call, 1.5 MB, 0.09 s |
| `relay(m)` dropped (`Memo` with text + nested `Inner`) | 131 B/call, 145.6 MB | 65 B/call, 73.3 MB |
| `val r = relay(m)`, field read | 131 B/call | 65 B/call |
| `make(i)` (fresh literal) dropped | 230 B/call, 289.6 MB | 131 B/call, 145.5 MB |
| `val r = make(i)`, field read | 230 B/call | 131 B/call |
| `descriptor_stat_snapshot_v1(1)` (`Result<Struct, i64>`, 100k) | 299 B/call | 299 B/call |

The remaining bytes for the nested `Memo` are the nested `Inner` block (deep
copy in relay, literal in make), which is deliberately not freed.

A use-after-free probe (relay, early-return relay, `mut` relay, stashing
relay, global, field, array element, mixed fresh/global branch, early-return
caller, loop-body caller, loop-carried `var`, returned result, captured
result, text field read then freed, copy semantics after the free; 8 struct
allocations between every free and the next read) prints byte-identical output
on base and fixed seeds: natively, under `SIMPLE_MEM_HARDEN=1` (freed bytes
poisoned 0xDE), under glibc 2.39's malloc debugger
(`LD_PRELOAD=libc_malloc_debug.so.0
GLIBC_TUNABLES=glibc.malloc.check=3:glibc.malloc.perturb=165`), and on the
seed JIT lane. Positive control: a seed rebuilt with the summary sabotaged to
admit every struct-returning function makes the same probe SEGV (rc 139) in
all three native modes, so the probe does see a wrong free. A two-file probe
(`use lib_rs.{make, relay, get_global}`) frees the imported `relay` results
(296 -> 148 B/iter) and leaves the imported global intact. The `make(5); x =
3` shape still returns `len=5` on the fixed seed. valgrind is not installed;
ASan was not attempted, because the C runtime archive is built by the seed's
cargo build script with no sanitizer lane and the native link would need the
ASan runtime added.

Seed tests: `compiler/tests/returned_struct_free.rs` (14 tests). Red first:
the first 10-test version ran on the base lowering with 6 free tests failing
and 4 alias tests passing. Sabotage: admitting every struct-returning function
fails 3 alias tests. The value-flow tests (`tail_assign`, tail `if`) and the
misplaced-mention tests (with a positive control through the same harness)
were added after review. `class_identity_kind_propagation`
32/32, `generic_struct_arg_value_semantics_jit` 2/2, `--lib mir::` 773 passed,
1 failed (`deref_assignment_after_multiline_call_lowers_to_mir`, the parser
failure recorded in the generic-alias bug, unrelated).
(2026-12-03: that failure was a stale test fixture, not a compiler defect;
fixed, see
`deref_assign_after_multiline_call_parsed_as_multiply_2026-09-01.md`
§ "Superseded 2026-11-29".)

Cross-language suite: all 17 workload binaries have byte-identical
disassembly between the two seeds (no workload drops or field-reads a fresh
struct result), so time and RSS cannot move; checksums identical for the 16
that complete (`tcp_echo_loopback` hangs on both, pre-existing). No
`peer_ratio_budgets` row moved, so none was tightened.

Pure-Simple twin (NOT implemented in this lane; needs Stage 2):
- callee summary: needs the entry-copy decision at
  `src/compiler/50.mir/_MirLowering/function_lowering.spl:1231`
  (`is_read_only_leaf`) and the copy at `:1283`
  (`copy_struct_value_recursive`) as one shared predicate, plus a module-level
  pass over the HIR functions before `lower_function` (`:587`);
- caller (a): the `HirStmtKind.Expr` arm at
  `src/compiler/50.mir/mir_lowering_stmts.spl:2302`;
- caller (b): the `Let` arm at `src/compiler/50.mir/mir_lowering_stmts.spl:2306`,
  with list-end and `return` exits hooked the way `emit_pending_resource_drops`
  is (7 of 15 `terminate_return` sites are hooked today; see "Remaining").
  The twin's per-backend aggregate representation (see "Remaining") applies.

## Result/Option wrappers (2026-12-02, Lane W)

The Lane T release did not reach `Result<Struct, E>` / `Option<Struct>`
returns. The seed now frees the wrapper box and the outer payload block of
such a result when the caller drops it. The caller shapes are the same as
Lane T: (a) a dropped call statement, or (b) `val r = f(..)` where every
other mention of `r` is one of these:

- a variant test (`is_ok`/`is_err`/`is_some`/`is_none`, lowered to
  `rt_enum_check_variant`/`rt_is_some`/`rt_is_none`);
- `r.unwrap()` (`rt_unwrap_or_trap`) as the root of a field chain;
- a cast of such a field chain.

These shapes keep everything: a bare `unwrap()`, `unwrap_err()`, `match`,
`?`, a store, a return, a pass, or a capture.

**The wrapper box is not provably private.** A plain `rt_free` would be a
use-after-free on the C runtime. `rt_enum_new` interns boxes by
`(enum_id, discriminant, payload)` while its 4096-entry table has room, so
`Err(-9)` is the same box on every call. Unit payloads (`None`, `Ok(true)`,
`Err(0)`) are process singletons. Every box is also registered in the
immortal registry, so a freed one would stay a "registered enum" at an
address malloc reuses.

The box is therefore released through a new fail-closed runtime call,
`rt_enum_release_fresh`:

- C: `src/runtime/runtime_native.c`, next to `rt_enum_new`.
- Rust twin: `runtime/src/value/objects.rs`.

It returns 0 and frees nothing for any of these:

- a value that is not a registered enum (this also catches a double
  release);
- a unit payload;
- the interned box for its key;
- a box owned by a transient scope or session. The Rust twin refuses
  whenever a scope or session is live.

Otherwise it unregisters and frees the box, never the payload.

The payload outer block is freed behind the Lane T heap-tag check. This is
exact only because the callee summary (`compute_fresh_wrapped_returns`)
admits a function only when every result leaf is one of these:

- `Ok(p)` / `Some(p)`, where `p` is fresh by the Lane T rule (struct
  literal, once-bound local, site-J-copied parameter);
- `Err(x)` with `x` of type `bool`/`i8..i64`/`u8..u32`;
- `None`.

`BoxInt` shifts and `bool` is a special, so an `Err`/`None` payload word is
never heap-tagged. `Err(text)` and `Err(u64)` (which can box to the heap)
are therefore not admitted. If the box is interned and kept, freeing its
fresh payload is still sound: no other holder can have built `Ok(p)` for a
pointer the callee just allocated, and a later `Ok(p')` at the reused
address gets back a box whose payload equals `p'`.

Not admitted, so these still leak:

- a callee carrying any attribute other than the review-only
  `@representation_boundary`;
- a call leaf;
- a generic, class, nested (`Option<Result<..>>`) or user-enum payload;
- `match` / `if val` bindings and `val s = r.unwrap()`. The payload is
  bound there, so it escapes under this rule.
  `native_tool_metadata_v1` (`match observed: Ok(value): value`) is in this
  group.

Evidence. Seed `compile --native`, C runtime, aarch64. Base sha256 prefix
`2e2214c024fdec73` to fixed `f56298320423fefb`; the probe binaries are byte-identical to those from the measurement seed, which also carried an env-gated sabotage switch, since removed:

| probe | base | fixed |
|---|---|---|
| `Ok(Memo{text, i64, Inner})`, `is_ok` + `unwrap().length`, 1M calls | 295 B/call | 131 B/call (the nested `Inner` and text, as Lane T) |
| `descriptor_stat_snapshot_v1(1)`, `is_ok` + `unwrap().size as i64`, 100k | 299 B/call | 149 B/call (`SIMPLE_MEM_HARDEN=1`: 331 -> 182) |

Use-after-free probe. 6000 iterations, more than the 4096 intern entries.
Each iteration does these, with 8 struct allocations between each free and
the next read:

- dropped `Ok`/`Err(-9)`/`Some`/`None` results;
- field reads after `churn`;
- alias callees: `Ok(G_MEMO)`, a global `Result`, `Ok(<stashed local>)`;
- a `kept` payload.

It prints byte-identical output on the base and fixed seeds in every
mode:

- plain native;
- `SIMPLE_MEM_HARDEN=1`;
- glibc `libc_malloc_debug.so.0` with
  `GLIBC_TUNABLES=glibc.malloc.check=3:glibc.malloc.perturb=165`;
- `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`;
- the seed JIT lane (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`,
  Rust runtime).

Positive control: a seed with the callee summary sabotaged to admit every
wrapped return SEGVs (rc 139) in all native modes and aborts on the JIT
lane (`free(): double free detected`).

Tests and checks:

- Seed tests: `compiler/tests/returned_result_free.rs` (6 tests). On the
  base lowering 3 failed and 3 passed (red). The sabotage fails the 2
  alias/escape tests.
- C selfcheck: `src/runtime/test/rt_enum_release_fresh_selfcheck.c`, wired
  into `check-runtime-hotpath-selfchecks.shs`.
- Rust unit test:
  `enum_release_fresh_frees_once_and_refuses_shared_shapes`.

Cross-language suite: all 17 workloads compile to byte-identical
disassembly on both seeds (about 37-103 KB, C runtime), with identical
checksums for all 17. No `peer_ratio_budgets` row moved, so none was
tightened.

Pure-Simple twin (NOT implemented; needs Stage 2):

- callee summary over the HIR functions, next to the Lane T one (see
  above). The leaf constructors are lowered at
  `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:3710`
  (`Ok`) / `:3755`.
- caller (a) and (b): `src/compiler/50.mir/mir_lowering_stmts.spl:2307`
  (`HirStmtKind.Expr`) / `:2311` (`Let`).
- the read shapes it must recognise: `rt_unwrap_or_trap` at
  `switch_operators_calls.spl:1123` and `rt_enum_check_variant` at
  `_MirLoweringExpr/expr_dispatch.spl:3708`.
- the release calls the same C `rt_enum_release_fresh`.

## Fix (2026-12-02, Lane Y): twin frees a non-escaping copy on exit

Port of the seed's #13383 to the pure-Simple compiler (what Stage 2 and the
self-hosted binary use).

- Escape scan: `struct_param_copy_escapes_v1`
  (`src/compiler/50.mir/_MirLowering/function_lowering.spl`). It keeps the seed's rule:
  the copy may be freed only when every mention of the parameter is the root
  of a pure `Field` chain. It walks the generated `hir_children_of`, so a bare
  mention anywhere (returned, bound, passed, receiver, array element, `for`
  iterable, struct literal field, named argument, interpolation) is an escape.
  It fails closed in three more cases: any `Await`, `Yield`, `CustomBlock` or
  `InlineAsm*`; a lambda that captures or mentions the parameter; and any
  mention under `Cast`, `As`, `ConvertCall`, `With`, `UnsafeBlock`,
  `Comprehension` or `HostGpuLane`. HIR symbols are unique, so the seed's
  shadowing checks (`Let`/`For` rebinding the parameter's index) have no twin.
  The free is also skipped for `async` functions and GPU kernels.
- Free: `emit_param_copy_frees_v1` (`MirLowering`), run after the tail
  return and before `end_function`. It rewrites every block whose terminator
  is `Ret`, so early returns and every tail form are covered without the
  per-exit hooks the record's trap 1 describes (only 7 of 15
  `terminate_return` sites call `emit_pending_resource_drops`). Lifted lambdas
  are lowered in a copied `MirLowering` and finish their own `MirFunction`, so
  the rewrite never touches them (trap 2). Each `Ret` block jumps to:
  `if copy != incoming: rt_free((copy & ~7) as ptr)`, then the original `Ret`.
  The `Ret` is moved by a direct terminator write
  (`MirBuilder.set_block_terminator_v1`), not by `set_terminator`, which
  would re-emit the `mut`-ref write-backs. Both words are bitcast to `i64` at
  entry, right after the copy, so the guard compares exactly the incoming
  handle and this entry's copy. `copy_struct_value_recursive` returns its
  source for a nil or null argument, and then nothing is freed. Only the outer
  block is freed.
- Backend gate (trap 3): the struct `Aggregate` is an untagged `rt_alloc`
  pointer on LLVM and `rt_alloc | 1` on the cranelift adapter. The JIT's
  `CodegenPipeline` lane (`70.backend/codegen.spl`) puts it in a stack slot,
  where `rt_free` would free a stack address. The seed's `(v & 7) == 1`
  heap-tag guard would never fire on LLVM's untagged pointer, so the twin
  guards with `copy != incoming` plus `& ~7`. The free is opt-in through
  `MirLowering.free_param_struct_copies` (default off). The driver sets it at
  its three `new_for_target` sites from `driver_mir_frees_param_struct_copies`
  (`80.driver/driver_mir_target.spl`), which is true only for `aot` mode with
  effective backend `llvm`. The call uses the C signature
  `void rt_free(void*)`, which is the declaration the LLVM runtime prelude
  already carries.

Tests: `test/01_unit/compiler/50.mir/struct_param_copy_free_on_exit_spec.spl`
has 5 examples: 2 frees for early return plus tail, 1 for a field-mutating
callee, 1 for a method on a field, 0 when the lowering is not opted in, and
11 escaping shapes with 0 frees. Red first: before the field existed every
example failed on the unknown field. With the field and no pass, the 3
positive examples failed (`expected 0 to equal 2/1/1`). Sabotage: forcing the
escape scan to "no escape" fails the escaping-shapes example. The existing
`struct_param_read_only_leaf_elision_spec.spl` stays 4/4. An LLVM IR probe
(`MirToLlvm.translate_module` on the lowered module) emits 3
`call void @rt_free(ptr ...)` and passes `opt -passes=verify`, both alone and
with the runtime prelude's `declare void @rt_free(ptr)`.

## Fix (2026-12-02, Lane M1): twin frees a returned struct the caller drops or only field-reads (#13447)

Port of the seed's #13447 (`returned_struct_free.rs`) to the pure-Simple MIR
lowerer (`src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl` + hooks in
`module_lowering.spl`, `function_lowering.spl`, `mir_lowering_stmts.spl`,
`_MirLoweringExpr/{expr_dispatch,switch_operators_calls,builtin_method_extras}.spl`,
and `80.driver/{driver_mir_target,driver_pipeline_lowering}.spl`):

- Callee summary (`compute_fresh_struct_returns_v1`): scans `module.functions`
  (skipped when `aop_advices` or `mock_decls` or `verification_capture_enabled`
  is active, and gated on `MirLowering.free_returned_structs`, enabled by
  `driver_mir_frees_returned_structs` only for `aot` + `llvm`). Admits plain
  non-generic free functions returning a concrete non-empty `SymbolKind.Struct`
  (not `Class`, `Enum`, `Bitfield`, or custom primitive) whose every result leaf
  (`Return` + tail `body.value`) is either a `StructLit` / struct ctor `Call`, a
  single-`Let` fresh-ctor local with no other non-field uses, or a non-`mut`
  parameter proven to keep its site-J entry copy by the shared
  `site_j_keeps_struct_entry_copy_v1` predicate.
- Caller shapes:
  - (a) discarded call statements (`HirStmtKind.Expr(call)` in both the
    discriminant fast-path and `match` arm of `lower_stmt_impl`) and discarded
    loop-body tail values (`lower_loop`, `lower_while`, `lower_for_range`,
    `lower_for_array_indexed`, `lower_for_range_stepped`, statement `Block`).
  - (b) `val r = fresh(..)` bindings (`maybe_register_struct_return_let_v1`,
    excluding functions with `transient_scope_*` / `session_heap_*` /
    `parse_closure_*_end` calls via `rsf_has_transient_scope_control_v1`)
    whose every non-`Let` mention is the root of a pure `Field` chain
    (`rsf_escape_scan_v1`, shared with `struct_param_copy_escapes_v1`) and
    follows the `Let` in its declaring `HirBlock` (`total == 1 + later`). Active
    per-block release frames (`returned_struct_release_frames`) emit guarded
    frees on normal block fallthrough (`pop_struct_release_frame_v1`), explicit
    `return` (`lower_return_expr`), and `?` early exits; `break`/`continue`
    skip block-end free safely (leak, never double free).
- Runtime guard (`emit_guarded_struct_free_v1`): skips blocks under active
  `loop_view_capture_v1` / `unwind_target`, and tests `(word & -8) != 0 and
  (word & 6) == 0` before calling `rt_free((word & -8) as ptr)`, skipping
  C `NULL` (`0`), Simple `nil` (`3`), and tagged runtime specials while freeing
  both untagged LLVM `rt_alloc` pointers (tag `0`) and heap-tagged pointers
  (tag `1`).

Unit spec: `test/01_unit/compiler/50.mir/returned_struct_free_spec.spl`
(verified statically + gate checks; no `native-build` / AOT LLVM RSS
measurement executed in this zero-build lane).

## Remaining

- **Twin free passes (`#13383` and `#13447`) are AOT-LLVM only.** The cranelift
  adapter's heap-tagged aggregate would accept the same frees, but its route
  from the driver was not traced, so it stays off. The JIT `CodegenPipeline`
  lane's struct aggregate is an 8-byte stack slot for every struct, which is
  wrong independently of this leak.
- **Twin does not yet port Lane W (`Result<Struct, E>` / `Option<Struct>` wrapper + payload release, `rt_enum_release_fresh`).**
- Generic `fn gen<T>(x: T) -> T: x` returns an alias of a struct argument:
  `generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md`.
- ~~Nested-of-nested inner leak (`Top.mid.leaf`, one level of inner frees
  only)~~: fixed in the seed, see "Two-level inner free" below. Pure-Simple
  twin ported at MIR level only (see "Pure-Simple twin of #14093" below).
- ~~Named literal local in a loop (`val p = Memo(..)`, 2 blocks per
  iteration)~~: fixed in the seed for field reads and lends to copying /
  read-only-leaf callees, see "Named literal local" below. Pure-Simple twin
  ported at MIR level only (see "Pure-Simple twin of #14093" below).
- ~~A callee that binds its parameter (`var x = m`) keeps its entry copy, the
  `x` copy, and the caller's literal~~: all three fixed in the seed, see "Entry
  copy dead after a copying binding" and "Bound local freed, literal lent to a
  bound-then-dead parameter" below. Pure-Simple twin: ported at MIR level only
  (see "Pure-Simple twin of #14205 / #14228" below).

## Lane N: nested inner free (2026-12-03) -- NOT implemented, design + tests only

Goal: free the inner value-struct block of a fresh returned struct
(`make`: 131 B/call, `relay`: 65 B/call remain after #13447/#13542). Decision:
no free is emitted, because the existing proofs do not establish sole
ownership of the inner block. An unsound inner free is a use-after-free.

What the current analysis does NOT show (measured on the base seed with
`compiler/tests/returned_struct_nested_free.rs`):

- `compute_fresh_struct_returns` admits `Memo(.., inner: i)` where `i` is a
  PARAMETER, a GLOBAL, or a local also pushed to an array (outer free count is
  1 for each). The leaf test inspects only the outer literal; the inner field
  initializer is never checked. The inner block there is shared with the
  caller / global / array.
- The caller proof (b) admits any pure `FieldAccess` chain, including one that
  ends in the struct-typed `r.inner` bound to a local that is returned, pushed
  or passed. The outer free is fine; an inner free would dangle that value.
- A struct literal's value-struct field may be stored by reference rather than
  copied, so even `Inner(v: n)` written inline is only exclusively owned if the
  callee never mentions it elsewhere.

Required before an inner free is sound (the plan):

1. Callee summary `fresh_nested: name -> [field index]`: field `f` is listed
   only when every result leaf is a struct literal (or a once-bound local
   literal / param entry copy with the field in `AggregateCopy.deep_fields`)
   whose `f` initializer is itself an inline `StructInit` of the field type, or
   the deep-copied field of the entry copy, and `local_escapes_except` shows no
   other mention of any local bound to that inner.
2. Caller proof: every mention of `r` is a field chain that ENDS in a non-heap
   scalar (check the `FieldAccess` expr type), so no inner handle is read out.
3. Emit: load field word, heap-tag check, `rt_free`, before the outer free.
4. Evidence per the lane brief: UAF probe (native, `SIMPLE_MEM_HARDEN=1`,
   `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`) with a sabotage positive control, and
   17-workload checksums with the C runtime.

Tests landed: three `#[ignore = "in-development"]` positives (outer + inner
free counts, red today) and live negatives pinning the outer-only counts for
inner-from-param, inner-from-global, inner-in-array, inner read into an
escaping local (returned / stored / passed), inner shared by two outers, and a
class-field outer. The negatives must stay green when the free lands.

## Inline-literal inner free (2026-12-03) -- implemented, literal slice only

Probe on the tip seed (native and interp agree): building an outer struct
deep-copies a value-struct field (`copy_if_value_type` -> `AggregateCopy`
with `deep_fields`, site F), so `Outer(inner: x)` never shares `x`'s block;
relay and `val k = r.inner` copy too. The inner block of a fresh result is
therefore owned by the outer block alone whenever the callee cannot have read
it out. Slice landed (seed only):

- Callee (`compute_fresh_inner_fields`): every result leaf of every
  definition is a struct literal written directly as the result (no local, so
  no callee mention), and field `i` is an inline struct literal of a
  value-struct type. One level; overloads must agree.
- Caller: a discarded call, or a `release_locals` local whose every mention
  is a field chain ending in a primitive scalar
  (`mentions_are_scalar_field_reads`). `r.inner`, `val k = r.inner`,
  `take(r.inner)`, `r.inner.method()` keep the inner.
- Emit (`emit_guarded_struct_free_with_inner`): inside the outer's heap-tag
  branch, `FieldGet` each listed field (owner name from the registry; no
  name -> outer-only) and free it behind its own heap-tag check, then the
  outer.

Not admitted (leak kept, negatives pin it): inner from a param / global /
local / array, relay entry copies (`drop_relay` stays in-development),
`Result`/`Option` payloads, inner levels below the first.

Evidence: probe `uaf.spl` (200k iterations: discarded / branch / scalar
reads / early return / escaping `val k = r.inner` / returned inner) prints
identical output on base and new seeds under plain native,
`SIMPLE_MEM_HARDEN=1`, and `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`; RSS
289,128 -> 148,240 KiB, 1.07 -> 0.78 s. Sabotage control (caller check forced
true) corrupts `acc` in all three modes. 17 cross-language workloads:
identical `simple_native` checksums, 0 failures. Pure-Simple twin: not
ported (`src/compiler/50.mir/` returned-struct free sites, see #13573).

## Inline-literal inner free: pure-Simple twin (2026-12-03) -- MIR level only

Port of the seed slice above to `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`
(on top of the #13573 twin). Same rules: callee
(`compute_fresh_inner_fields_v1`) -- every result leaf of every definition is a
struct literal / ctor call written directly as the result, field `i` is an
inline value-struct literal, overloads agree, one level; caller -- a discarded
call, or a released local whose every field chain (`rsf_field_chains_all_scalar_v1`)
ends in bool/int/float; emit (`emit_guarded_struct_free_with_inner_v1`) -- inside
the outer's guard, `emit_get_field` at the field index, free behind its own guard,
then the outer.

Twin-specific points: HIR expressions are untyped here (`has_type_` false), so
the inline-literal gate uses the ctor's own layout key
(`rsf_fresh_ctor_layout_key_v1`, the predicate `rsf_is_fresh_struct_ctor_v1` is
now built on) and the scalar-chain check resolves names through
`struct_field_order` / `struct_field_hir_type` from the callee's layout (fails
closed when unresolved). The twin guard is its existing `(w & -8) != 0 and
(w & 6) == 0` check, not the seed's tag==1 test. Verified at MIR level only
(`returned_struct_nested_free_spec.spl`, 7/7; `returned_struct_free_spec.spl`
counts updated like the seed's); no Stage 2 build or native run.

## Relay inner free (2026-12-03)

`compute_fresh_inner_fields` now also admits a return leaf that is a by-value
struct parameter. `fresh_struct_returns` already proves the param receives the
kept site-J entry copy (`site_j_keeps_entry_copy`, `AggregateCopy` with
`deep_fields`), so its value-struct fields are blocks of their own; the leaf
contributes `entry_copy_deep_value_fields(ret)`. Soundness requires every other
mention of the param to be a scalar field read (`mentions_scalar_except`), so
nothing reads an inner block out. Negatives: `relay_inner_pushed_to_stash_not_freed`,
`relay_inner_bound_then_stashed_not_freed`. `returned_struct_free.rs`
`drop_relay` 2->4 and `read_in_loop` 1->2 are the intended inner frees.

## Wrapped payload inner free (2026-12-03)

`Ok(p)` / `Some(p)` returns now also free the payload's solely-owned inner
value-struct blocks. Callee side: `compute_fresh_inner_fields(.., Some(wrapped))`
examines only the `Ok`/`Some` payload leaves (a direct `StructInit` literal, or a
by-value param relay whose other mentions are scalar reads); `Err`/`None` carry
no inner block. Caller side: the dropped call, or a `val r = f(..)` whose every
mention is a variant test or `r.unwrap().f1...fn` ending in a primitive scalar
(`wrapped_mentions_are_scalar_reads`); otherwise outer-only as before. The
wrapped free site calls `emit_guarded_struct_free_with_inner` on the payload.
A payload local (`val m = Memo(..); Ok(m)`) stays outer-only. Tests:
`returned_struct_nested_free.rs` (wrapped positives and negatives);
`returned_result_free.rs` counts raised by the inner frees (3,3)->(3,5) etc.

## Relay inner free twin (2026-12-03)

Pure-Simple twin of seed PR #13869. `rsf_def_inner_indices_v1`
(`returned_struct_free_v1.spl`) now also admits a result leaf that is a by-value
param (`Var`/`NamedVar`). The function is already in `fresh_struct_returns`, and
`rsf_def_returns_fresh_v1` proved the param keeps the site-J entry copy
(`rsf_param_keeps_entry_copy_v1`, re-checked by `rsf_relay_param_index_v1`), so
the param's value-struct fields are blocks of their own. The leaf contributes
`rsf_entry_copy_inner_indices_v1` (top-level fields only, mirroring
`copy_struct_value_recursive`; nested ones are not freed). Soundness needs every
other mention of the param to be a scalar field chain
(`rsf_field_chains_all_scalar_v1`). Specs: `drop_relay` frees outer+inner (2);
negatives `drop_relay_leak` (`STASH_INNER.push(x.inner)`) and `drop_relay_reslot`
(`val k = x.inner`) stay at outer-only. MIR level only; no Stage 2 build.

## Wrapped outer free twin (2026-12-03)

Pure-Simple twin of seed PR #13542, outer payload only (the inner free of #13883
follows as a separate change). `compute_fresh_wrapped_returns_v1`
(`returned_struct_free_v1.spl`) admits a function whose every result is
`Ok(S)`/`Some(S)` (S fresh by the `rsf_leaves_fresh_struct_v1` rule shared with
plain returns), a scalar `Err(..)` or `None`; `Err` must be int/bool, so a text
Err keeps everything. Caller side: a dropped call, or `val r = f(..)` whose every
mention is `is_ok/is_err/is_some/is_none()` or the root of `r.unwrap().f..`
(optionally under a cast; `rsf_escape_scan_ex_v1`, `rsf_wrapped_read_count_v1`).
`emit_wrapped_release_v1` reads the payload word and variant, calls
`rt_enum_release_fresh` on the box, then frees the payload block only inside the
`rt_enum_check_variant(w, id, 0)` branch. Divergence from the seed: the seed gates
on the heap tag; pure-Simple payload words are raw (an `Err(8)` is the word 8 and
a struct pointer is untagged), so the variant test is the gate and the existing
`(w & -8) != 0 and (w & 6) == 0` guard follows. The let binding of a wrapped call
is a copy of the handle (bound local != call temp), so the frame releases the
binding. Spec: `returned_result_free_spec.spl` (counts are
`(rt_enum_release_fresh, rt_free)`: drop_ok (3,3), read_ok/read_some (2,2),
loop (1,1), every escape/alias negative (0,0)). MIR level only; no Stage 2 build.

## Fresh call argument temporary (2026-12-03, seed)

`f(g(x))`: `g` returns a fresh struct, `f` takes its site-J entry copy, and
the caller's unnamed temporary was never freed (2 blocks per call for
`relay(make(i))`). The caller now frees it right after `f` returns.

Proof obligations, all static:

- the temporary is solely owned: the argument is a direct call to a
  `fresh_struct_returns` callee, lowered through the plain call arm into the
  register that sits at that position of the emitted `Call` and nowhere else
  (`record_struct_arg_temp` / `release_struct_arg_temps`, `lowering_stmt.rs`;
  a node lowered twice is poisoned);
- the callee never keeps the incoming block (`compute_entry_copy_params`,
  `returned_struct_free.rs`): every co-compiled definition passes the
  fresh-return summary gate, the parameter is a value struct that keeps its
  entry copy (`site_j_keeps_entry_copy` + `copies_as_value_struct`, the two
  conditions under which `copy_param_if_value_type` emits the copy), and
  every mention of the parameter is a field chain, a result leaf, or a bare
  argument to another direct call whose parameter keeps its entry copy;
- inner blocks freed with it are `fresh_inner_fields(g)` intersected with
  `entry_copy_deep_value_fields(type)`: solely owned by the temporary AND
  duplicated by the callee's copy. Text and array fields are shared with the
  copy and are never freed;
- callers with suspension or transient-scope control free nothing.

Not admitted (leak kept, negatives pin it): a read-only leaf callee (copy
elided; the temporary is only borrowed and could be freed by a separate
proof), a `mut` parameter, a callee that stores, binds or captures its
parameter or hands it to a `mut` parameter (the entry-copy argument alone
would admit these; the rule is deliberately narrower), generic callees,
methods, `Result`/`Option` temporaries, named locals.

### RSS is a step function of live blocks (explains the "unchanged" r0)

`relay(make(i))` dropped in a loop measured 577 -> 577 MB across #13869
although the binary gained two frees. The frees are real and correct: a
malloc-interposing shim (live set, double/unknown free detection) shows
2,000,000 more frees of the 8-byte class, 0 double frees, 0 frees of unknown
addresses, live blocks 8.0M -> 6.0M; MIR shows the freed registers are
`relay`'s result and its `FieldGet` at word 2, never `make`'s result, and
`relay`'s `AggregateCopy` has `deep_fields: [word 2]`. RSS did not move
because it is dominated by the `rt_alloc` registries (open addressing, x2
growth at 0.7 load, 16-byte entries; largest table 256 MiB at 6M-10M live
blocks), not by the blocks. Sweep of the loop count on that probe:

| iterations | live before #13869 | RSS | live after | RSS |
|---|---|---|---|---|
| 1.4M | 5.6M | 307 MB | 4.2M | 289 MB |
| 1.6M | 6.4M | 577 MB | 4.8M | 289 MB |
| 1.9M | 7.6M | 577 MB | 5.7M | 310 MB |
| 2.0M | 8.0M | 577 MB | 6.0M | 577 MB |
| 2.5M | 10.0M | 577 MB | 7.5M | 576 MB |

Steps sit at about 2.9M, 5.9M and 11.7M live blocks. Report live blocks next
to RSS for this class of probe; a 2M-iteration RSS pair can hide or double a
real change.

### Evidence (seed `native-build`, cranelift, C runtime, aarch64, 2M iterations)

Base `a734a058b11` (seed sha256 `df27a58650fb9f0a`) vs this change
(`c84ce4667e30dc88`), 4 runs each, A/B order alternated; RSS is
`/usr/bin/time` max RSS in kB / 1000, as in the rows above:

| probe | live blocks base -> new | max RSS base -> new | wall base -> new |
|---|---|---|---|
| `relay(make(i))` dropped | 6.0M -> 2.0M | 577 -> 145 MB | 1.84 -> 1.17 s |
| `drop_relay(make(i))` | 10.0M -> 6.0M | 577 -> 577 MB (same step) | 2.9 -> 2.4 s |
| `drop_relay(make(i))`, 1.9M iterations | 9.5M -> 5.7M | 577 -> 310 MB | |
| `make(i)` dropped (control) | 2.0M -> 2.0M | 145 -> 145 MB | |

Remaining per iteration, not addressed here (both fixed since, see "Inline
literal built in place" and "Entry copy lent to a copying parameter" below):

- 1 block, every shape: the inline `Inner(v: n)` literal in `make`. Its
  `StructInit` block is the SOURCE of the site-F `AggregateCopy` stored into
  `Memo`; the copy is freed with the outer block, the source never. This is
  the 145 MB floor (`content: "m"` is a `ConstString` and allocates nothing
  per iteration).
- 2 blocks in `drop_relay(make(i))`: `drop_relay`'s own entry copy of `m`
  (outer + inner). `relay(m)` is a bare mention, so
  `struct_param_copy_escapes` keeps it; with `entry_copy_params` that
  mention is provably non-escaping.

UAF probe (20,000 iterations; 8 kept allocations of different content between
every free and the next read): bound and dropped `relay(make(i))`, `sink`,
`reader`, two fresh arguments in one call, nested `sink(relay(make(i)))`,
leaf / `mut` / storing callees, a `mut` relay whose result IS the temporary,
a global argument, and callees that hand out the copy's text, array and inner
struct. Output is byte-identical on base and new seeds in plain native,
`SIMPLE_MEM_HARDEN=1`, `MALLOC_CHECK_=3 MALLOC_PERTURB_=165` and glibc
`libc_malloc_debug.so.0` (check=3, perturb=165); the shim reports 480,000
more frees (24 per iteration), 0 double, 0 unknown. The seed JIT lane
(`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`, Rust runtime) also prints
identical output on both seeds.

Sabotage control: a seed whose `compute_entry_copy_params` admits every
by-value struct parameter fails 3 negative tests and SEGVs (rc 139) on the
probe in all four modes (the `mut` relay result is freed under its reader).

Cross-language workloads (`compile --native`): 32 of 33 `bench.spl` binaries
have identical disassembly on both seeds; `parallel_reduce_pool` fails to
compile on both.

Seed tests: `compiler/tests/returned_struct_arg_temp_free.rs` (15 tests: 7
positive, 8 negative). Red first: 8 failed / 7 passed on the base lowering.
`returned_struct_free.rs` `read_in_loop` 2 -> 4 is the intended temp free.
Pure-Simple twin: not ported.

## Wrapped inner free twin (2026-12-03)

Pure-Simple twin of seed PR #13883, on top of the outer wrapped free (#13924).
Callee: `compute_fresh_wrapped_inner_v1` examines only the `Ok`/`Some` payload
leaves through `rsf_leaves_inner_indices_v1` (shared with plain results): an
inline literal inner, or a relay param whose entry copy is kept and whose other
mentions are scalar field chains. A payload bound to a local (`val m = ..; Ok(m)`)
or a param/global inner rejects the whole function (outer-only). Caller: a dropped
call, or `val r = f(..)` whose `unwrap()` chains all end in a primitive scalar
(`rsf_unwrap_chains_all_scalar_v1`); `r.unwrap().inner` stays outer-only. The inner
fields are freed by `emit_guarded_struct_free_with_inner_v1` INSIDE the variant-0
gate and the heap guard of `emit_wrapped_release_v1`. Spec counts
`(rt_enum_release_fresh, rt_free)` in `returned_result_free_spec.spl`:
drop_ok (3,3)->(3,5) (make_ok, make_some literal inner; make_ok_local stays 1),
drop_relay (1,1)->(1,2), read_ok/read_ok_cast/read_some (2,2)->(2,4) (two exits,
outer+inner each), read_in_loop (1,1)->(1,2). Negatives stay outer-only (1,1):
drop_ok_local, drop_relay_leak, drop_param_inner, read_inner_escapes. MIR level only.

## Arg temp free twin (2026-12-03, pure-Simple)

Pure-Simple twin of seed PR #13941 (`f(g(x))`: free the fresh struct temporary after
the call when the callee copies the parameter on entry and never keeps it). Only #13941
is mirrored; the in-place literal / callee exit free / heap-Err work of #13963 is not.

- `compute_entry_copy_params_v1` (`returned_struct_free_v1.spl`): link name -> per-position
  layout key. Every co-compiled definition must pass `rsf_def_shape_eligible_v1`, agree on
  the parameter layout, keep its site-J entry copy (`rsf_param_keeps_entry_copy_v1`), and
  mention the parameter only as a field chain, a result leaf, or a bare argument to another
  copying parameter (`rsf_param_mentions_private_v1`, via `rsf_escape_scan_v1`).
- Stricter than the seed in one place: a read-only leaf shape (field reads only, no call or
  method call) is never admitted. The seed elides that copy when the field types are scalar;
  this HIR often carries no field types, so the twin cannot always tell (the `leaf` fixture
  still copies here) and refuses to guess.
- Call arm (`switch_operators_calls.spl`): each argument that is a plain fresh-struct call is
  recorded (HIR position, register, producer); after the call, `release_struct_arg_temps_v1`
  frees it only when `Call <callee>` was emitted into exactly the call result with that
  register at that position and nowhere else, then `emit_guarded_struct_free_with_inner_v1`
  with `fresh_inner_fields(producer)` intersected with `rsf_entry_copy_inner_indices_v1`.
  The seed's poison-on-double-lowering rule has no twin: the twin keeps no per-expression
  register map, it records at the one lowering of the argument and re-verifies against the
  emitted `Call` (a second lowering yields a different register and fails the check).
- Per function gate `arg_temp_enabled` (saved/restored around inlined lambdas): no suspension,
  not async, no transient-scope control. Named-argument calls free nothing.
- Spec: `test/01_unit/compiler/50.mir/returned_struct_arg_temp_free_spec.spl` (15 examples:
  7 positive, 8 negative, same fixture as the seed's `returned_struct_arg_temp_free.rs`).
  MIR level only; no Stage 2 build.

## Inline literal built in place (2026-12-03, seed)

`Memo(.., inner: Inner(v: n))` allocated the `Inner` literal, snapshotted it
into a second block at site F (`copy_if_value_type` in
`lower_struct_init_expr`) and never freed the first: one block per
construction, the 145 MB floor of every 2M-iteration probe.

The literal is now stored as it is. Proof that the copy was unobservable,
checked per field in `is_inline_struct_literal_block`
(`lowering_expr_struct.rs`):

- the initialiser HIR node is a `StructInit` of exactly the declared field
  type, so it has no name and nothing else can mention it;
- its register is the `dest` of a `MirInst::StructInit` of that type, so the
  block was just allocated (an `@inject` constructor call, a boxed scalar or
  any other lowering of the node keeps the copy).

Every other initialiser (local, parameter, global, field, call result, `if`
expression) keeps its site-F copy. The callers that free a result's inline
inner block (`compute_fresh_inner_fields`) relied only on "the outer block is
the sole holder", which still holds. The todo-611 owned-field release plans
nested CLASS literals only (`owned_literal_fields` / `class_ok`), so the block
now stored raw is not picked up by it (pinned by a test).

Tests: `compiler/tests/struct_literal_inline_field_in_place.rs` (4 positive,
4 negative; on the base lowering the 4 positives fail).

## Entry copy lent to a copying parameter (2026-12-03, seed)

`fn drop_relay(m: Memo) -> i64: relay(m); 0` kept its own site-J entry copy
of `m` (2 blocks per call) because `relay(m)` is a bare mention. The copy is
now freed on exit in two more shapes (`param_copy_exit_plan`,
`returned_struct_free.rs`; `emit_param_copy_frees`, `lowering_core.rs`):

- a bare pass to a direct call at a position listed in `entry_copy_params`.
  That callee replaces the incoming handle with its own deep copy before its
  body runs and never keeps the incoming block, so the block is this frame's
  alone again when the call returns. A result leaf is NOT exempt here:
  returning the parameter hands the copy out;
- the inner blocks the entry copy deep-copied
  (`entry_copy_deep_value_fields`) are freed with the outer block when every
  other mention is a field chain ending in a primitive scalar, so none was
  read out. This also applies to the old field-read-only shape (#13383 freed
  the outer block only).

Lowering confirms every planned lend (`confirm_param_copy_lends`): the call
lowered through the plain call arm into `Call <callee>` with one operand per
argument and, at the planned position, a `Load` of the parameter's own slot.
A lend that lowered any other way, or was never lowered, keeps the copy. A
frame with `defer`, suspension or transient-scope control keeps the #13383
rule unchanged.

Not admitted (copy kept, tests pin it): the parameter returned, stored, bound
to a local, captured, or passed to a `mut`, read-only-leaf, storing or
generic parameter. A `mut` relay matters most: `fn via_mut(m): relay_mut(m)`
returns this frame's entry copy itself. `Ok(x)` around a parameter is not a
copying position either, so `relay_ok` callers still keep theirs.

Tests: `compiler/tests/struct_param_copy_exit_free.rs` (8 tests: 5 freeing, 3
keeping). Intended count changes: `class_identity_kind_propagation`
`non_escaping` 2 -> 4 and `escapes_by_arg` 0 -> 2 (`keep` copies on entry),
`returned_struct_free` `drop_aliases` 0 -> 2, `returned_struct_nested_free`
`drop_relay` 2 -> 4 and the two relay-escape negatives 1 -> 3 (the caller's
own copy; the relay result's inner is still kept).

## Heap `Err` payload: variant-gated wrapped release (2026-12-03, seed)

`Result<Memo, text>` got no release at all: the seed frees the payload behind
the heap-tag check only, so the summary had to refuse any `Err` whose payload
word could be a heap handle. `WrappedStruct::err_gated` now marks a `Result`
whose declared `Err` type is not a never-heap scalar. For such a type:

- `emit_wrapped_release` reads `rt_enum_payload` and
  `rt_enum_check_variant(r, 0, Ok)` (the test `r.is_ok()` lowers to) while the
  box is alive, calls `rt_enum_release_fresh`, and frees the payload (outer
  and inner) only in the `Ok` branch;
- the callee summary admits any `Err(x)` leaf. The `Ok` payload rule is
  unchanged.

The `Err` payload is never read as a struct and never freed (it stays with
its other holders, or leaks as before when it has none). Scalar-`Err` and
`Option` releases emit exactly the MIR they did. The caller shapes are
unchanged: `unwrap_err()`, `match` and `?` still keep everything.

Tests: `compiler/tests/returned_result_free.rs` (4 new: counts, the
structural "payload `rt_free` reachable only through the `Ok` branch, variant
read before the release", "scalar `Err` stays ungated", and a callee with a
`?` exit, which hands back the inner call's own `Result` and stays
unreleased for both `Err` flavours: its exit leaf is not a wrapper
constructor).

### Evidence for the three changes (seed `native-build`, cranelift, C runtime, aarch64)

Base `ad75738436e` (the #13941 head; seed sha256 `0cd4581f4da0a58b`) vs the
three changes together (`8f02eab82dc7bf9f`); 2M iterations, 4 runs each, A/B order
alternated, every run `checksum=2000000`. Live blocks are from the
malloc-interposing shim (0 double frees, 0 unknown frees in every row).

| probe | live blocks base -> new | max RSS base -> new | wall base -> new |
|---|---|---|---|
| `make(i)` dropped | 2,000,010 -> 10 | 145 -> 1.1 MB | 0.9 -> 0.4 s |
| `relay(make(i))` dropped | 2,000,010 -> 10 | 145 -> 1.2 MB | 1.4 -> 0.7 s |
| `drop_relay(make(i))` | 6,000,010 -> 10 | 577 -> 1.2 MB | 2.6 -> 1.0 s |
| `make_ok(i)` dropped, `Result<Memo, text>` | 8,000,134 -> 20 | 702 -> 1.1 MB | 2.2 -> 0.4 s |
| `val r = make_ok(i)`, `is_ok` + `unwrap().length` | 8,000,134 -> 20 | 702 -> 1.4 MB | 2.2 -> 0.4 s |
| `make_ok_i(i)` dropped, `Result<Memo, i64>` | 2,004,166 -> 20 | 145 -> 1.3 MB | 1.0 -> 0.4 s |
| `val m = Memo(.., inner: Inner(..))` in the loop | 6,000,010 -> 4,000,010 | 577 -> 289 MB | 1.6 -> 1.0 s |

Per item, measured on seeds built at each commit (single shim run plus one
RSS run each; live blocks / max RSS):

| probe | base | + in-place literal (`6fb9f866ad6a4bb9`) | + heap-`Err` release (`0e2d914457f3f7e4`) | + lent entry copy (`8f02eab82dc7bf9f`) |
|---|---|---|---|---|
| `make(i)` dropped | 2.0M / 145 MB | 10 / 1.1 MB | 10 / 1.3 MB | 10 / 1.1 MB |
| `drop_relay(make(i))` | 6.0M / 577 MB | 4.0M / 289 MB | 4.0M / 289 MB | 10 / 1.2 MB |
| `make_ok(i)`, text `Err` | 8.0M / 702 MB | 6.0M / 387 MB | 20 / 1.1 MB | 20 / 1.1 MB |
| `make_ok_i(i)`, `i64` `Err` | 2.0M / 145 MB | 20 / 1.4 MB | 20 / 1.1 MB | 20 / 1.3 MB |

With the payload block freed every iteration the next `Ok(p)` reuses its
address, so `rt_enum_new` returns the interned box and allocates none
(allocations 8.0M -> 4.0M in the `Result` rows). The named literal local in
the last row of the first table is freed by nothing (2 blocks per iteration
remain, not addressed).

UAF probe (20,000 iterations, 8 kept allocations of different content between
every free and the next read): in-place literals copied and mutated (`var b =
a`, a shared local inner, two levels, a class outer), entry copies that are
read, lent once, twice, recursively and across an early return, lent with an
inner handed out or replaced, returned, stored, aliased, passed to `mut` /
leaf / storing callees and through a `mut` relay, a global argument, and
`Result<Memo, text>` / `Result<Memo, Memo>` results with dynamic, shared and
kept `Err` payloads. Output is byte-identical on base and new seeds in plain
native, `SIMPLE_MEM_HARDEN=1`, `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`, glibc
`libc_malloc_debug.so.0` (check=3, perturb=165) and on the seed JIT lane
(`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`). Shim: allocations 16.15M
-> 11.52M, frees 1.01M -> 1.80M, live 15.14M -> 9.72M, 0 double, 0 unknown.

Sabotage control, one seed (`1dbea64fcecd6057`) with all three proofs
weakened and one probe per item that only its own sabotage can reach:

| sabotage | probe result |
|---|---|
| site F skips the copy for every initialiser | wrong value in all modes (`checksum=400359981` -> `299985`: a shared local inner is written through) |
| every bare call argument counts as a lend | SEGV (rc 139) in all modes: the `mut` relay result is freed under its reader |
| heap-`Err` gate removed, summary still admits | abort (rc 134); `SIMPLE_MEM_HARDEN`: `rt_free of untracked pointer`; shim: 19,998 double frees |

Cross-language workloads (`compile --native`): 32 of 33 `bench.spl` binaries
have identical disassembly on both seeds; `parallel_reduce_pool` fails to
compile on both. That shows no collateral change, not coverage: no workload
uses any of the three shapes. No `peer_ratio_budgets` row moved.

Seed tests: red first on the base lowering (18 failures: the positives and
the re-counted expectations; every negative passed), green after.
`--lib mir::` 933 passed, 1 failed
(`deref_assignment_after_multiline_call_lowers_to_mir`, unrelated, as
before; fixed since by #13958). Pure-Simple twin: none of the three is
ported.

## Two-level inner free (2026-12-03, seed)

`Top(mid: Mid(leaf: Leaf(v: n), k: n), n: n)` returned fresh leaked its
innermost block: the inner-free plan was a flat `(field index, type)` list,
so only `Top.mid` was freed with `Top`. One block per dropped or
scalar-read `make_top(i)`, two per `relay_top(make_top(i))` (the relay
result's and the temporary's `leaf`).

The plan is now a tree, `returned_struct_free::InnerFree { index, ty,
nested }`:

- literal leaf (`literal_inner_fields`): an inline struct literal of the
  field's value-struct type is listed, and so are its own inline literal
  fields, at every level. Each such block is built in place or deep-copied
  at site F, so only its enclosing block holds it;
- relay leaf and entry copies (`entry_copy_deep_value_fields`): the tree
  of `struct_deep_fields`, the same `AggregateFieldCopy.nested` tree the
  entry copy's `AggregateCopy` copies, so every listed level is a fresh
  block of the copy;
- every intersection (result leaves, overloads, the arg-temp
  `fresh_inner_fields ∩ entry copy`) is recursive (`intersect_inner`);
- `emit_guarded_struct_free_with_inner` recurses: each field's own listed
  sub-fields are freed (behind their own heap-tag checks) before the field.

The caller proofs are unchanged and already depth-independent: every mention
is a field chain ending in a primitive scalar, so `r.mid.leaf` (bound,
stashed, passed) or `r.mid` (returned, pushed) keeps every inner level.
Intended count change: `returned_struct_free.rs` `drop_aliases` 2 -> 3 (its
entry copy of `h: Holder` now also frees `h.m.inner`).

Tests: `compiler/tests/returned_struct_deep_inner_free.rs` (5 positive, 3
negative groups; red first: 6 failed / 2 passed on the base lowering).

Evidence (seed `native-build` via `SIMPLE_NATIVE_BUILD_RUST=1`, cranelift, C
runtime, aarch64). Base `ebdabc4367b` (seed sha256
`6f657eac070a36d5`) vs this change (`36da2fe3b1aae3ba`), 2M iterations,
live blocks from an `LD_PRELOAD` malloc shim (live set, 0 unknown/double
frees in every row), max RSS from `/usr/bin/time`:

| probe | live blocks base -> new | max RSS base -> new | wall base -> new |
|---|---|---|---|
| `make_top(i)` dropped | 2,000,008 -> 8 | 145 -> 1.1 MB | 0.87 -> 0.54 s |
| `val r = make_top(i)`, `r.mid.leaf.v` | 2,000,008 -> 8 | 145 -> 1.1 MB | 0.82 -> 0.47 s |
| `val r = relay_top(make_top(i))`, `r.mid.k` | 4,000,008 -> 8 | 289 -> 1.3 MB | 1.87 -> 0.89 s |

UAF probe (`uaf1.spl`, 20,000 iterations, 8 kept allocations between each
free and the next read): dropped / scalar-read / relayed / arg-temp /
`Ok`-wrapped two-level results, plus a leaf read out and stashed, a `Mid`
returned through its parent, and a relay that stashes `t.mid.leaf`. Output is
byte-identical on base and new seeds in plain native, `SIMPLE_MEM_HARDEN=1`
and `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`; the shim reports 220,000 more
frees (11 per iteration), 0 unknown frees.

## Named literal local (2026-12-03, seed)

`val p = Memo(.., inner: Inner(..))` in a loop body leaked both blocks every
iteration on native: nothing freed a literal-bound struct local. The todo-611
object block release (`array_move` `block_release_locals`) does cover such
locals, but only on the JIT lane (`lower_to_mir_jit`, `block_array_release`).

The literal now joins the returned-struct `release_locals`
(`StructReturnReleases::literal_locals`, `compute_struct_return_releases`):

- the single `Let` binds a `StructInit` of exactly the slot's value-struct
  type (`copies_as_value_struct`), and lowering confirms the stored register
  is the `MirInst::StructInit` just emitted (not an `@inject` constructor);
- the same proof as a fresh call result: no escape (`local_escapes_except`),
  every mention after the `Let` in its own list; freed at list fall-through
  (each loop iteration) and before each later `return`; `break`/`continue`
  edges leak;
- a bare argument is a lend, not an escape, at a position in
  `literal_lend_params`: `entry_copy_params` (the callee deep-copies on entry
  and never keeps the incoming block) or the new
  `compute_leaf_borrow_params` (non-`mut`, read-only leaf with the entry copy
  elided in every definition: it only reads non-value-type fields, stores
  nothing and runs no user code). Each lend is confirmed by
  `confirm_param_copy_lends`; an unconfirmed or not-yet-lowered lend keeps
  the block;
- inline inner literal blocks (`literal_inner_fields`, every level) are freed
  with it only when every other mention is a scalar field chain.

The JIT lane keeps one mechanism per slot: a slot the todo-611 object
release already proved (`block_release_locals`, which also frees owned
fresh text / array fields) stays with that path, so field-read-only
literals behave there exactly as before; only slots it does not cover (a
lend) get this release, and `struct_release_ready` then makes the
block-release check skip them. A module with AOP advice releases no
literal local (advice may wrap a lend's callee), like the other releases.

Not admitted (nothing freed, `struct_literal_local_release.rs` pins it):
returned, stored, captured, aliased (`val q = p`), reassigned, a method
receiver, passed to a storing, `mut` or generic parameter, a class literal.
Intended count change: `returned_struct_free.rs` `result_in_field` 0 -> 1
(the holder literal `h`, outer only; the stored call result is not freed).

Tests: `compiler/tests/struct_literal_local_release.rs` (5 positive, 2
negative groups; red first: 6 failed / 1 passed on the item-1 lowering).

Evidence (same lane and shim as above; base `6f657eac070a36d5`, this change
`fcfcf236429ff208`; 2M iterations):

| probe | live blocks base -> new | max RSS base -> new | wall base -> new |
|---|---|---|---|
| `val p = Memo(.., inner: Inner(..))`, `p.length + p.inner.v` | 4,000,010 -> 10 | 289 -> 1.1 MB | 0.93 -> 0.32 s |
| same, `reader(p)` (read-only leaf borrow) | 4,000,010 -> 10 | 289 -> 1.3 MB | 0.83 -> 0.31 s |
| same, `summ(p)` (callee copies on entry) | 4,000,010 -> 10 | 289 -> 1.3 MB | 1.38 -> 0.65 s |
| `val p = Top(mid: Mid(leaf: Leaf(..)))`, `p.mid.leaf.v` | 6,000,008 -> 8 | 577 -> 1.1 MB | 1.31 -> 0.45 s |
| same as row 1, callee does `var x = m` (control) | 12,000,010 -> 12,000,010 | 1,154 -> 1,154 MB | 2.96 -> 2.95 s |

The control row is a callee-side leak (the callee's entry copy and its
`var x = m` copy, 4 of the 6 blocks), plus the caller's literal: a bound
parameter is not a lend, so the caller keeps it. Not addressed.

UAF probe (`uaf2.spl`, 20,000 iterations, 8 kept allocations between each
free and the next read): literals lent to leaf / copying callees, a leaf
callee handing out the text field, inner read out (`val k = p.inner`,
`push(p.inner)`), stored by a copying callee, aliased through a `mut` relay
and a generic identity held in a variable across iterations, a method
receiver, field and inner stores into a `var`, a two-level literal with its
leaf pushed, early `return` after lends, `continue`/`break` after the `Let`.
Output is byte-identical on base and new seeds in plain native,
`SIMPLE_MEM_HARDEN=1`, `MALLOC_CHECK_=3 MALLOC_PERTURB_=165` and the seed JIT
lane (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`); shim: 138,658 more
frees, 0 unknown frees.

Sabotage control, one seed (`6c8d0214689d1564`): every bare call argument
counts as a lend, and the relay inner rule skips its scalar-mention check.
`uaf2` crashes in all five modes (the `mut` relay / generic alias is read
after the literal was freed); `uaf1`'s stash sum is corrupted in all modes
(`400060000` -> `8354880655296` plain).

JIT sandbox: its import allow-list (`LANGUAGE_RUNTIME`) has no `rt_free`, so
the first literal local in a sandbox module made it uncompilable
(`benign_corpus_runs_with_an_empty_allow_list`, corpus `t`). The sandbox now
lowers through `lower_to_mir_sandbox` (`MirLowerer::with_struct_releases(false)`),
which turns off the `returned_struct_free` releases planned per module:
fresh returns, wrapped returns, arg temporaries, entry-copy lends and literal
locals. The #13383 field-read-only entry-copy exit free is now gated on the
same flag (2026-12-04; corpus `sp` in `benign_corpus_runs_with_an_empty_allow_list`
was red with `import 'rt_free' is not in the import allow-list`, green after). Adding
`rt_free` to the allow-list would let sandboxed code free arbitrary
pointers. Final seed with the sandbox, AOP, and JIT todo-611 gates: sha256
`94eb843afc64f073` (probe rows re-verified: `l_read` / `l_leaf` / `l_pass`
4,000,010 -> 10 live, `l_deep` 6,000,008 -> 8 live, `n_drop` / `n_read`
2,000,008 -> 8 live, `n_relay` 4,000,008 -> 8 live, `l_copy` control
12,000,010 unchanged, 0 bad frees; `uaf1` and `uaf2` byte-identical in all 5
modes).

Cross-language workloads (`native-build`, Rust lane): all 34 `bench.spl`
binaries are byte-identical on base and new seeds (identical output too).
That shows no collateral change, not coverage: no workload uses a
literal-bound struct local or a two-level inner literal. No Stage 2 build
ran on this seed.

## Pure-Simple twin of #13963 (2026-12-03) -- MIR level only

Twin of the three seed items above, in `src/compiler/50.mir/`. Verified with
MIR-level specs only; no Stage 2 build, native run, RSS or UAF probe.

**1. Inline literal built in place, site F ported (closed at MIR level, owner
decision 2026-12-04).** The twin's `lower_struct_construct_core`
(`_MirLoweringExpr/switch_operators_calls.spl`) now mirrors the seed's site F
(`lowering_expr_struct.rs`, `copy_if_value_type` except
`is_inline_struct_literal_block`): every declared value-struct field
initialiser is snapshotted with `maybe_copy_struct_value` (the deep copy site J
uses), unless it is an inline literal / constructor of exactly the declared
type (`rsf_fresh_ctor_layout_key_v1`), which is built in place. Like the seed,
local, param, global, field, call-result and `if` initialisers are all copied
(a call result may alias a place). Pinned by
`test/01_unit/compiler/50.mir/struct_literal_inline_field_in_place_spec.spl`:
`make` 2 aggregates / 1 raw, `make_nested` 3 / 2, `make_bound` 2 (unchanged);
`from_local` 3 / 0 (was 2 / 1), `from_param` 3 / 0 (was 2 / 0), `from_global`
2 / 0 (was 1 / 0), `from_field` 4 / 0 (was 3 / 0), `from_call` 2 / 0 (was 1 /
0), `value_semantics` (`var i = Inner(v: 1); val m = Memo(inner: i); i.v = 9`)
3 / 0: `m` stores a reloaded snapshot, never `i`'s block. MIR-level specs only;
no Stage 2 build, native run, RSS or UAF probe.

**2. Entry copy lent to a copying parameter.** `rsf_param_copy_exit_plan_v1`
(`returned_struct_free_v1.spl`) replaces `struct_param_copy_escapes_v1`
(deleted). The site-J copy is freed on exit when every bare mention of the
parameter (`rsf_escape_scan_v1`) is a positional argument of a direct call at a
position `entry_copy_params` lists with the same layout
(`rsf_param_copy_lend_count_v1`). A result leaf is not exempt. The lends are
planned only while `arg_temp_enabled` holds, which requires
`free_returned_structs` plus no suspension, no `async` and no transient-scope
control. Every planned lend must be confirmed in the call arm
(`confirm_param_copy_lends_v1`, called after `release_struct_arg_temps_v1`):

- `Call <callee>` went into exactly the call result;
- the operand at that position is the parameter's own bound local;
- the callee's layout at that position matches.

The copy is kept unless the confirmed count equals the planned count and no
lend went bad (`param_copy_lends_confirmed_v1`). A lend lowered twice, or
through any other arm, keeps it. The state is saved and restored around nested
`lower_function`. The deep-copied inner blocks (`rsf_entry_copy_inner_indices_v1`)
are freed with the outer block in `emit_param_copy_frees_v1` when the frame is
plain and every field chain ends in a primitive scalar
(`rsf_field_chains_all_scalar_v1`). This applies to the old field-read-only shape
too. The twin has no HIR `defer` node, so the seed's `has_defer` check has no
counterpart.

Spec `struct_param_copy_free_on_exit_spec.spl`:

- Existing examples (copy free only): `non_escaping` 2 -> 4, `mutates` 1 -> 2
  (the inner frees). `method_on_field` stays 1 (`m.inner` is a receiver).
  `escapes_by_arg` stays 0: with only `free_param_struct_copies` set there is
  no `entry_copy_params`.
- New examples, with both opt-ins, are the seed's `struct_param_copy_exit_free.rs`:
  - `reader` 2, `drop_relay` 4, `lend_reader` 2;
  - `lend_twice` 2, `two` 8;
  - `rec` 4, `early` 6;
  - `lend_inner_out` 3, `inner_bound` 1;
  - returned / stored / aliased / captured 2 (the relay result only);
  - to_mut / via_mut / to_leaf / to_keep / to_generic 0;
  - transient frame: `reader` 2, `lend_in_transient` 0, `read_in_transient` 1.
- Red first: 8 of 13 failed on the base lowering.

**3. Heap `Err` payload.** `rsf_wrapped_enum_name_v1` no longer requires an
Int/Bool `Err` type. This was the only gate left. `emit_wrapped_release_v1` has
always freed the payload only inside the `rt_enum_check_variant(w, id, 0)` (Ok)
branch, with the payload and variant read before `rt_enum_release_fresh`.
`rsf_def_returns_fresh_wrapped_v1` already admitted any `Err(..)` leaf. So the
twin has no ungated scalar-`Err` path, and the seed's "scalar Err stays
ungated" test has no twin analogue. Spec `returned_result_free_spec.spl`, with
counts as (releases, frees):

- `drop_text_err` and `drop_struct_err` are (1,2); `read_text_err` is (2,4).
- A structural check (`err_gate_verdict`) confirms three things:
  - the variant test and the payload read precede the release in the release
    block;
  - the block branches on that test against constant 0;
  - the Ok branch reaches 2 `rt_free` blocks and the Err branch reaches 0.
- `drop_via_try_text` and `drop_via_try_i64` stay (0,0): a `?` exit is not a
  wrapper leaf.
- `drop_aliases` and `read_aliases` now use `global_text_err`.
- `err_text_reused` is now a live negative and stays (0,0).
- Red first: 2 of 16 failed; green 16/16.

## Pure-Simple twin of #14093 (2026-12-04, MIR level only)

Twin of the seed's two-level inner free and named literal local (this doc's
"Two-level inner free" and "Named literal local" sections). The twin is
opt-in as before: `free_returned_structs` (AOT LLVM). MIR counts only; no
native-build / live-block measurement was run for the twin.

**(a) Inner-free tree.** Every inner-free plan (`fresh_inner_fields`,
`fresh_wrapped_inner`, `returned_struct_inner_syms`, the entry-copy plan) is
now a tree, stored as a flat `[i64]` of `rsf_tree_node_v1` nodes
`[index, child word count, ..children]` (no recursive struct; no type per
node, because emission only loads the word at `index` of the block it frees).
`rsf_leaf_inner_indices_v1` lists each inline literal field and its own inline
literal fields at every level; `rsf_entry_copy_inner_tree_v1` lists every level
`copy_struct_value_recursive` deep-copies (same per-field rule, copy chain as
cycle guard); `rsf_intersect_indices_v1` intersects recursively;
`emit_guarded_struct_free_with_inner_v1` and `emit_param_copy_frees_v1`
free each field's sub-fields first, each behind its own heap-tag guard.
`rsf_entry_copy_inner_indices_v1` keeps its old top-level-indices meaning.

**(b) Literal-bound struct local.** `scan_literal_struct_let_v1` admits
`val p = Memo(..)` (value struct, `rsf_fresh_ctor_layout_key_v1`, so classes
are out) when the escape scan finds no escape, every bare mention is a lend,
and every mention is after the single `Let` in its own list. Lend positions are
`literal_lend_params` = `entry_copy_params` plus read-only-leaf borrows
(`rsf_param_is_leaf_borrow_v1`: non-`mut`, no `mut`/`me`/async sibling, not a
strict-nogc short param, `struct_param_read_only_leaf_v1` in every definition).
Lowering registers the literal only when the binding holds the aggregate the
literal just emitted (`last_literal_object_local`, read before
`maybe_register_literal_object_let_v1` zeroes it), plans its lends as
`param_copy_lend_*` entries, and `emit_object_release_for_sym_v1` frees it on
an edge only when every planned lend lowered as the plain call
(`param_copy_lends_confirmed_v1`). Inline inner literal blocks go with it only
when every field chain is a scalar chain. `compute_entry_copy_params_v1` no
longer needs a `fresh_struct_returns` member (as the seed): a module with only
literal locals scans.

Fail-closed gates, as the seed: no free in a module with AOP advice, mocks or
verification capture; a slot the todo-611 literal-object release already
admitted stays with it (`free_literal_object_locals` turns this release off);
`break`/`continue` edges leak.

Spec `test/01_unit/compiler/50.mir/struct_literal_local_release_spec.spl`
(15 examples, the seed's fixtures and counts): `drop_make` 3, `read_deep` 3,
`drop_relay_fresh` 6, `arg_temp` 3, `drop_ok` 3, `leaf_stashed` /
`mid_returned` / `mid_passed` 1, `drop_relay_leak_fresh` 4;
`lit_loop_read` 2, `lit_loop_pass_copying` 2, `lit_loop_pass_leaf` 2,
`lit_deep` 3, `lit_field_store` 2, `lit_early_return` 4, inner read out 1,
every escaping shape 0. Red first: 10 of 15 failed on the base lowering.
Two existing expectations moved, both as in the seed: `returned_struct_free_spec`
`result_in_field` 0 -> 1 (the holder literal `h`, outer only), and
`returned_result_free_spec` `fresh_wrapped_inner` is now the tree `[2, 0]`
(was `[2]`). Re-run green: `returned_result_free` 16/16,
`returned_struct_free` 11/11, `returned_struct_nested_free` 9/9,
`returned_struct_arg_temp_free` 15/15, `struct_literal_inline_field_in_place`
4/4, `struct_param_copy_free_on_exit` 13/13.

Not mirrored: the seed's JIT sandbox switch (`lower_to_mir_sandbox`
`struct_releases = false`); the twin is opt-in and default off, so there is
nothing to switch off. The callee-side `var x = m` entry copy (control row)
is freed by the seed since 2026-12-04; ported later, see "Pure-Simple twin of #14205 / #14228".

## Entry copy dead after a copying binding (2026-12-04, seed)

`fn bind(m: Memo): var x = m; ...` kept the site-J entry copy of `m` for the
whole call although the binding (site G, `copy_if_value_type`) deep-copies it
and `x` is a private block. `param_copy_exit_plan` now exempts a `Let` whose
initializer is exactly the bare parameter and whose declared and initializer
types are the parameter's own type (`ParamCopyExitPlan::binds`). The entry
copy is then freed on exit like a field-read-only copy (outer, plus the inner
blocks when every other mention is a scalar field chain).

Fail-closed: lowering confirms each planned binding (`param_copy_binds`,
`param_copy_binds_ok`): the `Let` must have emitted an `AggregateCopy`
(register changed across `copy_if_value_type`); a binding never lowered or
lowered without a copy keeps the entry copy. Same frame gate as lends (no
suspension, `defer` or transient-scope control). Unchanged and still kept:
`mut` parameters, other bare mentions (returned, stored, captured, pushed,
`x = m` reassignment, `mut`/non-copying callee argument), generic parameters.
`x` itself is not freed.

Tests: `compiler/tests/struct_param_copy_exit_free.rs` (`BIND_SOURCE`, 3 new
tests; red first: 2 failed / 9 passed). Intended count changes:
`aliased` 2 -> 4 (it moved from the keep list), and
`class_identity_kind_propagation` `escapes_by_binding` 0 -> 2.

Evidence (seed `native-build` via `SIMPLE_NATIVE_BUILD_RUST=1`, aarch64, 2M
iterations, `val p = Memo(.., inner: Inner(..))` literal in the caller, callee
`var x = m; x.length = x.length + 1; x.length`; live blocks from an
`LD_PRELOAD` malloc counter shim, max RSS from `/usr/bin/time`). Base seed
sha256 `daea86fb935f58d7` (release/1.0.0 `8e66df0a23e`) vs this change
`946ae9bf67f9607a`:

| probe | live blocks base -> new | max RSS base -> new | wall base -> new |
|---|---|---|---|
| `l_copy` shape (callee `var x = m`) | 12,000,010 -> 8,000,010 | 1,154 -> 577 MB | 3.17 -> 2.39 s (one run each) |

Output identical (`total=2000001000000`). The remaining 8M blocks per 2M
calls are the caller's literal (2) and `x` (2). UAF probe (20,000 iterations,
8 kept allocations between each free and the next read; `x` mutated then
returned, `m` read after the binding, `x` stashed): byte-identical on both
seeds in plain, `SIMPLE_MEM_HARDEN=1` and `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`.
Tests: simple-compiler `mir::` 955 passed; the 9 `rt_free`-counting
integration test files (123 tests) and driver `jit_error_paths_parity` (79)
pass.

## Bound local freed, literal lent to a bound-then-dead parameter (2026-12-04, seed)

Closes the two blocks #14205 left in the `l_copy` shape (`fn bump(m: Memo):
var x = m; x.length = x.length + 1; x.length`, caller `val p = Memo(..,
inner: Inner(..))` in a loop).

(A) The bound local `x`. `val x = m` / `var x = m` of a by-value, non-`mut`
parameter of the local's own value-struct type now joins the literal-local
release (`StructReturnReleases::literal_locals`, flagged in `bind_locals`):
`x` is freed when its list falls through and on every `return` after its
`Let`, under the same rules as a literal local (single `Let`, every mention
after it in its own list, every mention a field chain or a confirmed lend, no
`defer` / suspension / transient scope). Lowering confirms the `Let` emitted
the `AggregateCopy` of exactly the loaded parameter as its last instruction
(`vreg != pre_copy_vreg`, `src == raw_vreg`). The copy's deep-copied inner
blocks (`entry_copy_deep_value_fields`) go with it when every other mention is
a scalar field chain or a lend (`bind_locals` flag); otherwise outer only.
Returned, pushed, captured, aliased (`val y = x`) or reassigned `x` is kept,
as is the copy of a `mut` parameter.

(B) The caller's literal. A parameter whose only bare mention is such a
binding is "bound-then-dead": the callee still makes its site-J entry copy
and `x` deep-copies that, so the incoming block is never kept.
`param_mentions_private` (`compute_entry_copy_params`) now exempts that
binding, so the parameter is an entry-copy parameter and a literal local
(`literal_lend_params`) or a fresh call-argument temporary (`arg_temp`)
passed to it is freed after the call. Confirmed per call by the existing
`confirm_param_copy_lends`. A callee that also stores / captures / passes `m`
on, or takes it `mut`, gets no lend.

Intended count changes: `struct_param_copy_exit_free.rs` bound shapes gain the
`x` free (`bound_var` 2 -> 4, `bound_twice` 2 -> 6, `aliased` 4 -> 6, ...),
`bound_inner_out` / `bound_to_mut` 0 -> 2; `class_identity_kind_propagation`
`escapes_by_binding` 2 -> 4; `returned_struct_arg_temp_free` `arg_rebind` 0 -> 2
(`rebind(make(1))` is now a freed temporary). A lambda in the frame keeps
everything (`bound_captured` 0).

Tests: `compiler/tests/struct_bind_local_release.rs` (9; red first: 6 failed /
3 passed on the base lowering).

Evidence (seed `native-build` via `SIMPLE_NATIVE_BUILD_RUST=1`, aarch64, 2M
iterations; live blocks from an `LD_PRELOAD` malloc counter, max RSS from
`/usr/bin/time`). Base (release/1.0.0 `d6014229467`, i.e. with #14205) seed
sha256 `eb209e23c1d60ef3` vs this change `b936ecc643a583fb`:

| probe | live blocks base -> new | max RSS base -> new | wall base -> new |
|---|---|---|---|
| `l_copy` shape (callee `var x = m`, caller literal) | 8,000,010 -> 10 | 577 -> 1.1 MB | 2.31 -> 0.97 s (one run each) |

Output identical (`total=2000001000000`). UAF probe (20,000 iterations, 8
kept allocations per call: `x` mutated then returned, `m` read after the
binding, `x` pushed, `m` pushed, scalar-only mutation of `x`, caller literal
read after the call): byte-identical output on both seeds in plain,
`SIMPLE_MEM_HARDEN=1` and `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`; the new seed
frees 280,000 more blocks (14 per iteration), no double free.
Tests: simple-compiler `mir::` 955 passed; the 10 `rt_free`-counting
integration test files (132 tests) and driver `jit_error_paths_parity` (79)
pass.

Pure-Simple twin: ported at MIR level only, see "Pure-Simple twin of #14205 / #14228" below.

## Pure-Simple twin of #14205 / #14228 (2026-12-05, MIR level only)

Twin of the seed's three bind items (entry copy dead after `val x = m`, the bound
local `x` freed, the caller's literal lent to a bound-then-dead parameter), in
`src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl` (+ one line in
`mir_lowering_stmts.spl`, fields in `mir_lowering_types.spl`, per-function
save/restore in `function_lowering.spl`, transient-owner roots). Opt-in and default
off exactly as before (`free_param_struct_copies` / `free_returned_structs`). MIR
`rt_free` counts only: no native-build, live-block or RSS measurement was run for the
twin, and no board/QEMU run.

- **Entry copy (#14205).** `rsf_bind_lets_v1` lists the `Let`s whose initializer is
  exactly the bare parameter (declared type, when present, the parameter's own
  value-struct type). `rsf_param_copy_exit_plan_v1` admits `bare == lends + binds`,
  only in a plain frame (no suspension / async / transient scope) and with no closure
  in the body (the seed's "a lambda keeps everything" trap; the twin has no HIR
  `defer`, as noted for #13963). Each bind is planned into
  `param_copy_lend_planned` and `param_copy_bind_lets`.
- **Confirmation (fail closed).** The seed confirms `vreg != pre_copy_vreg` and a last
  `AggregateCopy`. The twin copies field by field, so `maybe_copy_struct_value` records
  the local it materialised (`last_struct_value_copy_local`) and
  `confirm_param_bind_let_v1` accepts the Let only when the bound local is exactly
  that copy of the parameter's own local. An unconfirmed or never-lowered bind keeps
  the entry copy (`param_copy_lend_bad` / count short).
- **Bound local (#14228 A).** `scan_literal_struct_let_v1` also admits `val x = m` of a
  by-value non-`mut` parameter (not `self`/`me`) of the local's own value-struct type,
  into `literal_struct_release_syms` + `literal_bind_params`, under the literal-local
  rules (one `Let`, every mention after it in its own list, bare mentions only lends,
  no closure in the frame). Inner blocks go with it (`rsf_entry_copy_inner_tree_v1`)
  only when every other mention is a scalar field chain, else outer only.
  Registration requires the Let to have copied (`bind_copied`).
- **Bound-then-dead lend (#14228 B).** `rsf_param_mentions_private_v1` exempts the
  copying bind, so the parameter joins `entry_copy_params` / `literal_lend_params` and a
  caller's literal local (or a fresh call-argument temporary) is freed after the call.

Spec: `test/01_unit/compiler/50.mir/struct_bind_local_release_spec.spl` (12 cases, the
seed's 9 `struct_bind_local_release.rs` tests plus the `BIND_SOURCE` shapes; red first:
12 total, 5 passed, 7 failed on the base; green: 12 passed). Moved counts in existing
specs are listed in the PR (same intended moves as the seed: `escapes_by_binding`,
`aliased`).

Not mirrored: the seed's `has_defer` gate (no HIR `defer` node here), and the
`block_array_release` interaction (no analogue). The `me` receiver is never a bind
source.
