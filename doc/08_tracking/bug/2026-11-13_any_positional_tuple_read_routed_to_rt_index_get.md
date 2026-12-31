# Positional `t.N` on an `Any` receiver lowered to `rt_index_get` — native json values read as nil

- **Date:** 2026-11-13
- **Status:** SUPERSEDED 2026-12-30 by `any_tuple_readers_use_native_layout_2026-12-30.md`; the JSON items under "Still open" were not re-checked
- **Severity:** High — every `std.common.json.types` reader (`json_get_type`,
  `json_to_number`, ...) is broken in native builds; `json_to_number` then
  segfaults (rc 139)
- **Area:** `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`
  (`lower_index_expr`, `is_any_runtime_index_base`),
  `src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl`
  (positional-field desugar)
- **Follows:** `2026-11-13_cranelift_mcp_json_deep_clone_f64_call_abi.md` § Open

## Symptom

Frozen Windows Phase 2 (`build/diag-phase4/phase2.exe`), 4-module json fixture:
`json_get_type(json_number(2.5))` prints `null`, the runtime logs
`rejected invalid array handle before dereference; probable compiler/FFI ABI
mismatch`, and `json_to_number(n)` segfaults.

## It is not Cranelift-specific

Reduced fixture (no json import; `fn mk(v: f64): ("number", v)`,
`fn tag_of(v: any) -> text: v.0`), same frozen compiler, `THREADS=1`:

| backend | `tag_of(mk_int(7))` | `json_get_type(json_string("hi"))` | `tag_of(mk(2.5))` | `json_get_type(json_number(2.5))` |
|---|---|---|---|---|
| cranelift | empty | `null` | empty | `null` |
| llvm | empty | `null` | empty | `null` |

Both print the same runtime error. Int, text and f64 payloads all fail, so this
has nothing to do with f64 boxing. The tuple layout (`rt_alloc` block of N
words) is the same on both backends.

## Root cause

c69643f2a0e (2026-10-27) sends every index read on an `Any` runtime-value base
through `rt_index_get`, so that an unsafe `x[3]` on a byte-packed `[u8]` reads
correctly. HIR desugars positional `t.N` into the same
`Index(base, IntLit(N))` node, so `value.0` on `value: any` took that path
too. A native tuple is a raw `rt_alloc` block, not a registered
array/string/dict, so `rt_index_get` (`src/runtime/runtime_native.c`) returns
nil (3) for it. Before c69643f2a0e such a read was a native word load.

## Fix

- HIR: the synthesized positional index literal now carries the base's span.
  Before, it carried `e.span`, which is span id 0 (`expr_field_access` gets no
  real span).
- MIR: `index_is_tuple_positional(base, index)` (a literal index whose span
  equals a non-empty base span) keeps a positional read off the `rt_index_get` route,
  so it falls through to the native GEP+load path that erased-handle tuple
  reads already use. A source `x[N]` literal has its own token span, so
  c69643f2a0e's unsafe `x[3]` behaviour does not change. A synthesized node
  whose base and index both carry `Span.empty()` is never positional, so it
  stays on `rt_index_get`.

Regression: `test/01_unit/compiler/50.mir/any_index_read_spec.spl`, case
"keeps a positional t.0 read on an Any receiver a native tuple word load":
fails without the fix. Two direct-lowering cases cover the span rule: an Index
whose base and IntLit spans are both `Span.empty()` on an `Any` receiver still
calls `rt_index_get` (fails if the non-empty-span guard is removed: 7/8), and an
Index whose IntLit carries a non-empty base span does not. Full spec: 8/8. The
`x[3]` rt_index_get case still passes.

## Open

- Tuple destructure desugars (`lower_tuple_destructure`,
  `match_index_projection`) also emit `Index(base, IntLit)` with their own
  spans. On an `Any` base they still take `rt_index_get`.
- Under `SIMPLE_BOOTSTRAP=1` a non-tuple-typed base still goes through
  `rt_array_get`, which raw tuples do not satisfy either (behaviour from before
  c69643f2a0e, unchanged here).
- Native verification of the fixture needs a Phase 2 rebuild that carries this
  change.

## Rechecked on rc.87 (2026-12-30)

x86_64 Linux, `native-build --release --source src/lib --entry-closure`,
library of `release/1.0.0` plus PR #22338 (that PR does not touch these reads).

| Program | `SIMPLE_BOOTSTRAP=1` | variable not set |
|---|---|---|
| `fn first(value: any) -> text: value.0`, called with `("ab", "cd")`, one file | empty, "rejected invalid array handle" | `ab` |
| `json_get_type(json_string("x"))` | empty | SIGSEGV |
| `json_serialize(json_string("x"))` | `null` | not reached |

- With `SIMPLE_BOOTSTRAP=1` this is the gap listed under Open. In
  `src/compiler/50.mir/_MirLoweringExpr/expr_index_return_match_v1.spl` the value
  `by_getter` is true for every base that is not known to be a tuple, so the
  read goes to `rt_array_get`. Leaving out `tuple_positional_read` there should
  close it. Not tried: it needs a compiler rebuild.
- Without the variable the fault address is inside
  `lib.common.json.types.json_get_type`, 0x14 bytes after its start. The same
  kind of read on a tuple made in the same file works, so the cause is
  something else. It was not found.

## JSON library fixed (2026-12-30)

The crash without the variable came from the constructors. `json_string` and
the others had no declared return type, so a caller in another file treated the
result as an integer and boxed it. `json_get_type` then read a wrong address.

Changed in `src/lib/common/json`:

- Constructors declare `-> any`.
- Readers take `any?` and read the pair through its real type
  (`val pair: (text, f64) = present`, then `pair.1`). An untyped `.1` gave raw
  float bits without the variable and nil with it.
- `json_to_*` keep `-> any?` (`json_to_array`: `[any]?`) and box the payload
  before returning it. Precise results made each direct comparison with a plain
  value a compile error (E1003) under the Rust seed.
- `json_serialize`, `json_stringify`, `json_format` and `json_pretty` take `any?`.
  With `any`, native `json_serialize(json_parse("{\"n\":7}"))` printed `{}`.
- `json_object_set` lost the update and `json_validate_schema` refused a matching
  type in native code; both are fixed.

Check: `sh test/01_unit/lib/common/json/native/json_values.shs <compiler>`
compares one program under `run` and both native modes with fixed output. All
three pass on rc.87.

Still open:

- Comparing a reader result without unwrapping is false:
  `json_to_string(json_string("Ada")) == "Ada"`. This happens under `run` and in
  both native modes, and under `run` it did so before this change too. Another
  native program got true for the same comparison, so rely on neither. Use `??`
  first. Specs that compare such a result directly fail on rc.87 with
  "Expected true, got true", before this change too; the Rust seed passes them.
- `any as u64` gives a wrong number in native code on rc.87. Bind the result to
  a typed local first (`val n: f64 = json_to_number(v) ?? -1.0`).
  `src/os/tooling/clang_worker/protocol.spl` cast directly and gave wrong
  offsets; fixed here (frozen copy, owner approved) and in ormastes/simple-os#705.
- Under `run`, `.is_none()` on a missing `any?` stops with "unresolved method
  call: is_none (receiver kind nil)" (rc.87 and a build of the 2026-12-30
  release). The Rust seed accepts it.
- An `any?` passed to an `any` parameter stays wrapped.
- With `SIMPLE_BOOTSTRAP=1`, a function `-> any` that passes on another call's
  `any` (`fn plain() -> any: json_number(3.0)`) boxes it as an integer, and
  reading the result crashes. `json_object_set` and `json_object_remove` build
  the pair themselves to avoid it. The other `-> any` functions in
  `object_ops.spl`, `array_ops.spl` and `path_ops.spl` still have that form.
- A raw nil or an optional stored in a JSON array crashes native code (exit 139):
  `xs.push(nil)` and then `json_serialize(json_array(xs))`, or
  `json_array_append(arr, json_object_get(o, "n"))`. `run` is right, and so are
  the same values in an object and `json_parse("[1,null]")`. Cause not found.
- A `text` field of a typed pair read inside an `if val` block is cut to one
  bit in native code. The readers avoid that form.
- Other library functions without a declared return type can fail the same way.
  They were not checked.

## Superseded (2026-12-30)

The fix above is reverted. Since PR #22281 a tuple in an `any` is a runtime
tuple (`rt_tuple_new`), not a raw block, so a positional read on an `Any`
receiver goes to `rt_index_get` like `x[N]`. `index_is_tuple_positional` is
gone and the case in `any_index_read_spec.spl` expects the new route. The Open
items above (destructuring, `SIMPLE_BOOTSTRAP=1`) are closed by the same change. See
`any_tuple_readers_use_native_layout_2026-12-30.md`.
