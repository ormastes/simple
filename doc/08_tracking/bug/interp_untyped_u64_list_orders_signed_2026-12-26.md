# interp_untyped_u64_list_orders_signed_2026-12-26

Status: fixed (2026-12-27, wave4b-hir-interp), P2. Lane: self-hosted interpreter.

`Value.Int` holds 64 bits and no sign, so `sorted`, `min`, `max` and the text of
a list take the sign from the static type of the expression
(`resolve_expr_hir_type`). Where that type is not found the numbers count as
signed, without a message:

```
val a: any = [18446744073709551615u64, 5u64]
print "{a.sorted()}"      # [-1, 5], should be [5, 18446744073709551615]
```

The same happens for a parameter without a type (`fn f(xs)`), for a field `[T]`
of a generic struct and for a parameter `[T]` of a generic function. With
`val a: [u64]` the result is right.
