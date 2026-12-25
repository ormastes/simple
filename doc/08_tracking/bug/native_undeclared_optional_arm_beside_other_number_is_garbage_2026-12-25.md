# Undeclared if/match: an optional number beside another number type prints a wrong number

**Status:** verification_pending

`i64?` beside `0.5`, or `i32?` beside an `i64`, in an `if` or `match` without a declared type gave a wrong number natively. It is now `E-OPT-JOIN` in every profile.

Measurements and log: `db/native_undeclared_optional_arm_beside_other_number_is_garbage_2026-12-25.sdn`.
