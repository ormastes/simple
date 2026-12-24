# Native: a container keeps a wide integer in a narrow slot

**Status:** OPEN (P2; writes to a declared narrow array that is a field stay wide)
**Date:** 2026-12-23

The id names the first case that was found, `val xs: [[u8]] = [[n]]`. The defect is wider: LLVM native code narrows a
value on its way into a container only for the packed storage of `[u8]` and for an enum payload. An indexed read with a
known element type narrows again, so `xs[0] as i64` often looks right while a print, `==` and a copy show the wide value.

Measured with an rc.78 `native-build`, `n: i64 = 4294967297` in `i32` slots, `n = 300` and `200` in `u8` and `i8` slots:

| Program | Native | Right |
| --- | --- | --- |
| `val xs: [i32] = [n]`, printed; the same as argument, result, field, default and `[i32]?` | 4294967297 | 1 |
| `push`, `append`, `insert`, `extend`, `xs[0] = n`, `xs = [n]`, `[1] + [n]` on `[i32]` | 4294967297 | 1 |
| `b.concat([n])` on `[i32]`, `E.L([n])` with `L([i32])` | 1 | 1 |
| `val xs: [[u8]] = [[n]]`, `xs[0][0]` and printed | 300 | 44 |
| `xs.push([n])`, `xs[0] = [n]` on `[[u8]]`, printed | 300 | 44 |
| `[[n]; 2]`, `[v for v in [n]]`, `[n].map(..)` bound to a narrow array | wide | narrow |
| `val t: (u8, i8) = (300, 200)` from variables | 300, 200 | 44, -56 |
| `Dict<text, i32>` value | 4294967297 | 1 |
| a module variable `[[u8]]` or `[i32]` | wide | narrow |

The tuple gives 300, 200 in rc.78 `run` and on the seed interpreter, and 44, -56 on the seed JIT. Since the repair of
`selfhosted_hir_interp_narrow_cast_store_keeps_wide_2026-12-22` the self-hosted interpreter gives 44, -56 as well, so the
two self-hosted lanes differ there now. The interpreter is right.

Earlier text of this record and of that row called the native result 44 for the one-level cases. That was measured
with an indexed read.

## 2026-12-23: slots with a declared element type are repaired

Array, tuple and dict literals, repeats, nested arrays, `push`, `append`, `insert`, `set`, index and whole assignment,
arguments, fields, results, branch arms and module variables now wrap. Spec:
`test/01_unit/compiler/mir/container_narrow_int_element_native_repro_spec.spl`.

Still wide: `val s = xs + [n]` without an annotation, `concat` and `extend` with a wide array, and an array value of
another element type, such as a comprehension or a `map` result bound to a narrow array. These need a rule first: an
element-wise conversion, or a type error.

## 2026-12-23: annotated narrow-int array literals preserve declared element width

`let_declared_type_override_v1` in `src/compiler/50.mir/mir_lowering_stmts.spl` now returns `4` for
`HirTypeKind.Array(_, _)` when the declared annotation is a narrow-int container (`declared_container == 2` and
`self.has_narrow_integer_elements(declared)`), preserving the explicit `[i32]` / `[[u8]]` annotation over an unsuffixed
integer literal's inferred `[i64]` / `[[i64]]` while retaining runtime/ownership metadata. Prevention spec:
`test/01_unit/compiler/mir/container_narrow_int_annotated_init_prevention_spec.spl` with fixture
`test/fixtures/compiler/narrow_slots/annotated_init.spl`. Rebuilt Stage-2 binary verification and the design rule for
unannotated `concat`/`extend`/comprehension/`map` conversions remain pending before closure.

## 2026-12-24: a field still keeps wide values

`test/fixtures/repro/vpclean_r2d/narrow_field_push.spl`, linked runs. Release sources `c4b42024e6e` (LLVM) and the Stage 2 of
`52511d7e419` (LLVM and Cranelift) print the same:

| Write to `xs: [i32]` of a struct | Printed | Right |
|---|---|---|
| `h.xs.push(4294967297)` | `[1, 4294967297]` | `[1, 1]` |
| `h.xs.insert(0, 4294967297)` | `[4294967297, 1]` | `[1, 1]` |
| `h.xs[0] = 4294967297` | `[4294967297]` | `[1]` |

The same writes to a local with a declared type are right, and so is a push into a `[u8]` field.

The seed (sha256 `c0c02d58fbd3`) differs by mode. `run`, `run --interpret` and `run --mode=jit` print the table above and `bytes [1, 44]`.
`run --mode=interpreter` is wrong for the push and the insert, right for the index store (`[1]`), and prints `bytes [1, 300]` for the
`[u8]` field, where 44 is right.
