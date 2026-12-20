# Nested u8 compound field store

For compiler maintainers checking the Rust seed interpreter's handling of a
`u8` field inside a nested struct. Each scenario uses 300 as a `u16` operand and
checks the field after the store.

| Operation | Initial field value | Expected field value |
|---|---:|---:|
| `*= 300u16` | 4 | 176 |
| `/= 300u16` | 176 | 0 |
| `%= 300u16` | 176 | 176 |

Multiplication produces a result outside the field's range. The write stores
the low eight bits. Division and remainder use the full operand of 300.

The executable checks are in the [prevention spec](../../../../../../test/01_unit/compiler/95.interp/interpreter/u8_field_compound_store_prevention_spec.spl).
