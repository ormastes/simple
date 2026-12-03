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

Remaining per iteration, not addressed here:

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
