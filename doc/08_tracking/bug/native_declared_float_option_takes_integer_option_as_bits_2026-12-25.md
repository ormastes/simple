# Native: an i64? put into a declared f64? place keeps the integer bits

**Status:** fixed

An `i64?` in a place declared `f64?` keeps its integer bits natively. Also on release 5760ea8aca2 without group I.

Measurements and log: `db/native_declared_float_option_takes_integer_option_as_bits_2026-12-25.sdn`.
