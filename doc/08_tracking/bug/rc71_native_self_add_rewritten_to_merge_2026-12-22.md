# rc.71 native: `X = X + y` gives wrong values for module variables, f64 fields and array elements

- Status: fix-implemented-verification-pending (the rewrite is gone from release/1.0.0 source; no binary built from that source was run for this record)
- Severity: P1 (wrong values without any message)
- Observed: 2026-12-22 on rc.71 `simple.exe native-build` (llvm, x86_64-pc-windows-gnu, entry closure), sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older, see option_narrow_trait_field_assign_empty_owner_2026-11-29
- Related: hir_interpreter_no_merge_arm_for_desugared_scalar_add_2026-12-01, collection_desugar_scalar_merge_rewrite_2026-07-29, compound_plus_assign_call_rhs_rewritten_to_merge_2026-11-06

## Repro

```
var _g: i64 = 0

class Box:
    f: f64

fn add(held: i64):
    _g = _g + held

fn main() -> i64:
    add(100)
    print "{_g} want 100"
    val b = Box(f: 0.5)
    val g = 0.25
    b.f = b.f + g
    print "{b.f} want 0.75"
    0
```

Measured: `_g` stays 0, and `b.f` becomes 4602678819172646912.0, which is the
bit pattern of 0.5 read as an integer. The two halves were measured in separate
probe programs, with these same statements.

Third form, measured with the two statements of
`_offset_layout_subtree_ip` (simple_web_html_layout_renderer_layout_foundation.spl:496)
copied into a probe:

```
g_bx[node_index] = g_bx[node_index] + dx      # [i32], dx = 24: 10 becomes 13, not 34
```

## Condition

All must hold:

- the statement is `X = X + y`, with X on the left of the `+`;
- both X are the same path of names, fields and indexes, and every index is
  itself such a path: `a[i]` counts, `a[1]` and `a[i + 1]` do not;
- y is not a literal, a unary or a binary expression. A name, field, call,
  index, cast or parenthesised name counts.

| X | Result with rc.71 |
|---|---|
| module `var` of i64, i32, f64, text | the new value is not stored |
| f64 field, also nested, through `self`, or of an element of a `self` array | garbage: 0.5 + 0.25 gives 4602678819172646912.0 |
| f64 field of an element of a local array, `xs[i].f` | y is not added: 0.5 stays 0.5 |
| f32 field | garbage; `+=` gives 0.0 as well |
| `a[i]` of i64, i32, u64: module, local, parameter, `self` array | y >> 3 is added: 200 + 50 gives 206, 20 + -25 gives 16 |
| `a[i]` of f64 | not added in a local array (1.5 stays 1.5); right in a module array |
| `a[i]` of text; Dict<i64, i64> and Dict<text, i64> with a variable key | right |
| i64, i32, i16, i8, u64, usize, u32, u16, u8, text field, also of an array element | right |
| module `var` of array type | right (extended in place) |

`X += y` is right in every measured case except the f32 field, and evaluates an
index call once. Also right: `t = X + y` then `X = t`, `X = y + X`,
`X = X + k * 2`, `X = X + a + b`, `X = X - y`, `X = X * y`, and a literal y.

The other rewrites in the same file were measured as right: `x = x + [v]`,
`x += [v]`, `x = x.push(v)`, `d[k] = d[k] + [v]` and `for c in s.chars()`.
Local variables were right in 69 combinations of type (i64, i32, f64, text) and
source of the value (name, call, field, element, Dict, `??`, cast, tuple).

## Cause (read in the tag source, matches every measured case)

1. `src/compiler/10.frontend/desugar/collection_desugar.spl`,
   `try_rewrite_assign_pair`, Pattern B, rewrites `X = X + y` to `X.merge(y)`
   before types are known. `is_definite_scalar_addend` exempts only literals,
   unary and binary expressions.
2. `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`,
   `lower_unresolved_array_merge`, adds the scalars and copies the sum back
   into the receiver local. For a module variable that local is the temporary
   made by `LoadGlobal`, and nothing emits a `StoreGlobal`. The machine code
   shows it: the sum goes to a stack slot that is never read.
3. For an f64 field the receiver local appears to hold the raw word with an
   integer type, so `mg_recv_float` is false and the bits are cast with an
   integer-to-float conversion. This step is inferred from the value printed.
4. For `a[i]` the element is a tagged runtime word (value << 3) while y is raw,
   so the sum is short by a factor of eight in y. Also inferred: `y >> 3`
   explains every wrong integer measured.

The same pass (Pattern E) also drops the assignment in `x = x.merge(y)` when
`merge` returns a new value. That was read, not run.

## Which source has it (read only)

| Source | Rewrite |
|---|---|
| 8d226d6a95bd (rc.71), c6a67125d50e (rc.75) | present |
| 8340099bede6e, release/1.0.0 at aa74604c293d | removed |

## Workaround

Write `X += y`. For programs built with rc.71 only, do not commit it for this
reason: current source compiles the old form as written. For an f32 field use
`t = X + y` and store `t`; that form was measured for f64, not for f32.

## Prevention test

`test/01_unit/compiler/frontend/self_add_not_rewritten_to_merge_spec.spl` checks
the rewrite count for the three forms, for call and cast addends, and that an
append of an array literal is still rewritten.
**It has not run to a result yet.** With rc.71 as the runner it was stopped by the
8 GB memory cap after 407 s, before the first check. A native program with the
same five checks was stopped by its 1500 s limit during code generation. Run the
spec with a newer binary before closing this record. The failing side is shown
only by the native measurements above, not by this spec.

## Not proven

No binary with the rewrite removed was run. The effect of `+=` on an f32 field
(0.0) has no known cause, and it is not known whether current source has it.
