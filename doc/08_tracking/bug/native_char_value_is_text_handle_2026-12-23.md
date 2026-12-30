# Native: a `char` parameter, `match` or stored `char` loses the character

**Status:** OPEN (P1), belongs to `char_literal_lexer_switch_staged_2026-11-03`
**Date:** 2026-12-23

Measured with the lowering of 82861d236f7 and the C runtime; the seed is right in every line.

| Program | Native |
| --- | --- |
| `fn show(c: char)` printing `<{c}>`, called with `'a'` | `<>` |
| `fn is_a(c: char) -> bool: c == 'a'` with `cs[0]` | false |
| `match c: case 'a': 1; case 'b': 2; case _: 3` in a function that takes a `char` | 3 |
| `var o: [char] = []; o.push('a'); o[0] == 'a'` | false; the array prints right |
| `for c in cs` over a `[char]`, first use of `c` | the process dies |
| `cs.push(98 as char)`, then the array printed | `[a, 98]` |

A character literal is still a text in both compilers, so the word is a text handle. The type `char` is lowered to a 32-bit code point,
which cuts the handle. The lexer switch of the row above decides which of the two it will be.

Repaired on 2026-12-23 for the methods that take an element out of an array: `remove`, `first`, `last`, `get`, `pop` read the slot as
text (`array_element_native_reads_spec`, `chars.spl`). `first` and `get` killed the process before.

## What it waits for

There is no interim repair. The row waits for the lexer switch (`char_literal_lexer_switch_staged_2026-11-03`) and for the character
box of decision 2: then a literal is a code point, and `char` has one representation. Until then the table above holds for native code.

No known site depends on it. A search on 2026-12-23 for `char` as parameter, result, field, element and cast in `src/compiler` and
`src/lib` found: the HIR codec (`CharLit` is only made with the switch on), `RuntimeValue.as_char` (no caller), code points cast with
`as char` in `encoding/unicode_scalar.spl`, `external_text.spl` and `sosix/text_boundary.spl` (they are numbers, never literals), and
one `[char]` comparison in `editor/services/diagnostics.spl`, whose native result was measured right.

## Generic struct field (2026-12-26)

`struct Box<T>: v: T`, `fn has(b: Box<char>, a: char) -> bool: b.v == a` is false for equal values, and
`for b in xs: d = b.v; if d == a` kills the process. The field keeps the whole text handle and the read of a `char` shifts it right
by three; the parameter is the same handle cut to 32 bits. The generic field is not the cause: `fn isb(a: char) -> bool: a == 'b'`
is false for `'b'` too. `fn same(a: char, b: char) -> bool: a == b` is right for one-byte literals only because they share one handle;
`same(t[1], 'b')` with `t = "abc"` is false. A repair of the field alone would compare cut handles.

## Native code-point fix without lexer flip (2026-12-26)

Status remains **OPEN** (pending Stage 2/3 rebuild and Cranelift native execution against the updated compiler). The default of
`SIMPLE_CHAR_LITERAL_LEXER` remains **OFF**.

Implemented in `work/char-code-point-20261226`:
- One representation (ADR-005): unboxed `i32` Unicode scalar (`MirTypeKind.Char`, LLVM `i32`, Cranelift `CL_TYPE_I32`), boxed at
  `RuntimeValue` boundaries as `RT_CHAR(cp) = (((1<<40) | (cp & 0x1FFFFF)) << 3) | 3` (`TAG_SPECIAL`, never `TAG_INT`).
- Runtime `rt_to_string` (C `src/runtime/runtime_native.c`, Simple `src/runtime/simple_core/core_string.spl`, Rust
  `src/compiler_rust/runtime/src/value/sffi/io_print.rs`) renders `RT_CHAR` via `rt_char_from_code` (Rust: `v.as_char()`).
- MIR lowering (`50.mir`): `mir_single_scalar_code_point` + `lower_expr_for_char_slot_v1` / `coerce_local_to_char_v1` convert
  one-scalar literals (and 1-char `text` expressions flowing into `char`-typed sinks) into `i32` code points without changing
  untyped or text-typed literals; `box_runtime_value` boxes `Char` as `RT_CHAR`; `decode_runtime_value` decodes `RT_CHAR`, cold-path
  heap 1-char text (e.g. untyped `Box(v: 'b')`), and raw scalar payloads; `enum_payload_value`, `NullCoalesce`, `ExistsCheck`,
  `lower_tuple_lit`, `lower_unresolved_array_push` (single eval), `insert`, `lower_array_lit`, `lower_dict_lit`/`lower_dict_key`,
  `lower_binary_expr`, `lower_expr_for_slot`, `lower_declared_enum_payload_expression`, `function_lowering.spl`, `CharLit` match/expr,
  `.ord()`, `remove`, `first`/`last`/`pop`/`get`, and `hof_elem_needs_type_v1` now keep `MirTypeKind.Char`.
- Specs added under `test/01_unit/compiler/50.mir/`: `native_char_code_point_repro_spec.spl` and
  `native_char_code_point_prevention_spec.spl`. Existing `array_element_native_reads_spec.spl` passes 13/13.
- Overlap note: `work/rel100-native-list-print-20261225` rewrites `HirTypeKind.Char` to `Str` inside
  `render_enum_payload_array_elements_v1` for `[char?]`; after this fix `[char?]` stores `RT_CHAR` so that hunk must keep `Char`.
