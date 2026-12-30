# Self-hosted native: arithmetic on a generic field behind an optional converts to 0

- Status: verification_pending (2026-12-30, Wave 5F-37). Severity: P2. Date: 2026-12-30.
- Related: `native_field_arithmetic_to_int_parses_as_text_2026-12-30` (the same for other fields, fixed)
- Spec: `test/01_unit/compiler/50.mir/generic_field_optional_arithmetic_to_int_spec.spl`

```simple
struct Box<T>:
    item: T

fn f(b: Box<i64>?) -> i64:
    if b.is_none(): return -1
    (b.item + 1).to_i64()
```

The LLVM IR unboxes the field with `rt_value_as_int_wide` and adds 1, then passes
the sum to `rt_string_to_int_lenient`, which gives 0. `b: Box<i64>` without the
optional, and `b.item.to_i64()` alone, are right. `(b.item + 1) as i64` avoids it.

A `T` field holding an `i64` is stored boxed (`rt_value_int_wide`), and its declared
type is `T`, so it proves nothing. The repair is to put the type arguments of the
narrowed owner into the field type (`substitute_struct_type_params` exists) for the
result of the arithmetic, without calling the stored word a plain number.
