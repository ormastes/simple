# Native: [x, "a"] with an optional number gives wrong elements

**Status:** verification_pending
**Severity:** P1
**Found:** 2026-12-24

`val l = [x, "a"]` with `x: i64?`: natively both elements read as wrong values; the interpreter is right.

```simple
fn j(x: i64?) -> text:
    val l = [x, "a"]
    "{l[0]} {l[1]}"
print j(Some(3))
```

```text
native: (false, 0) (true, 6989586621679009792)
interpreter: 3 a
```

Native code now refuses the literal (option_element_of_v1); the interpreter still accepts it. Decision 37 makes it an error in every lane later. Related: native_unannotated_mixed_literal_takes_first_element_kind_2026-12-24, native_literal_with_list_element_beside_text_2026-12-24.
