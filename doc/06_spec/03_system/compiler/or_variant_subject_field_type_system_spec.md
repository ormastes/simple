# Native enum owner tests

Run `bin/simple test test/03_system/compiler/or_variant_subject_field_type_system_spec.spl` on a POSIX checkout with the self-hosted compiler and LLVM available. Each example builds its fixture directory as an entry closure, then executes the binary. Compilation and execution must both succeed, stderr from the binary must be empty, and stdout must match every expected line.

| Fixture | Subject | Expected lines |
| --- | --- | --- |
| direct_mixed | Typed parameter | 1, 1, 0 |
| property_mixed | Imported field | 1, 1, 0 |
| nested_field | Nested imported field | 1, 1 |
| call_field | Field of a returned record | 1 |
| index_field | Field of an indexed record | 1 |
| untyped_foreach | Element of an inferred array | 2 |
| prescan_symbolkind | Field of an unwrapped optional imported record | class-layout, struct-layout, none, none, none, none |

The prescan case covers `phase3_prescan_symbolkind_workaround_2026_10_10`.
Another enum declares the same two names at different ordinals. Resolving
`Class | Struct` against that enum would misclassify the inputs. A bare
binding would incorrectly accept a function, field, or enum. An absent
symbol must also leave the default result unchanged.
