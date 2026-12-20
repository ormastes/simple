# u8 compound field store

For compiler maintainers reproducing the Rust seed interpreter issue
`u8_field_multiply_assignment_parity_2026-12-11`.

1. Construct a point whose `u8` field contains 4.
2. Multiply the field by 300 using `*=`.
3. Read the field and verify that it contains 176, the product modulo 256.

The executable check is in the [reproducer spec](../../../../../../test/01_unit/compiler/95.interp/interpreter/u8_field_compound_store_reproducer_spec.spl).

<details>
<summary>Executable scenario</summary>

```simple
var point = CompoundStorePoint(value: 4)
point.value *= 300
expect(point.value as i64).to_equal(176)
```

</details>
