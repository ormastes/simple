# Undeclared if/match: an optional number beside another number type prints a wrong number

**Status:** closed (2026-12-28) — verified on admitted Stage-2 (`E-OPT-JOIN`, RC=1) and `optional_arm_join_native_spec` 21/21 + `unknown_word_beside_float_spec` 10/10 + `untyped_optional_arm_join_spec` 17/17 PASS.

`i64?` beside `0.5`, or `i32?` beside an `i64`, in an `if` or `match` without a declared type gave a wrong number natively. It is now `E-OPT-JOIN` in every profile. A word of unknown type beside a float gets the warning `W-JOIN-UNTYPED-WORD`.

`val n: i64? = s.len()` with a length of 3 read as nil natively; `xs.first().unwrap()` did the same. Both are repaired.

Measurements and log: `db/native_undeclared_optional_arm_beside_other_number_is_garbage_2026-12-25.sdn`.
