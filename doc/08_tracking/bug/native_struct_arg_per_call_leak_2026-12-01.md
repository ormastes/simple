# Native: every call with a struct parameter allocates a copy that is never freed

- **Id:** native_struct_arg_per_call_leak_2026-12-01
- **Severity:** P2 (unbounded RSS growth in hot loops; no wrong values)
- **Status:** open, worked around in the spl fp memo (#13234)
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
