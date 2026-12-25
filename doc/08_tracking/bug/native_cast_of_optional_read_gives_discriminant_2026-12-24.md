# Native: `(xs.last() as i64)` gives 0 and `(xs.pop() as f64)` garbage

**Status:** verification pending (needs a rebuilt Phase 3 binary)
**Severity:** P1, silent wrong value

`pop`, `first`, `last` and `get` give a `T?`. A cast took that option for an enum:
an integer target got the discriminant (0), a float target the handle.

By decision 21, rule 2, an operand is a checked place: the cast converts the
element, and an absent element stops the program. The self-hosted interpreter does
so for `last`, `first` and `pop`; for `get` it refuses even a present element
(`interp_cast_of_get_option_refused_2026-12-24`). Repair: `lower_cast_or_convert` in `50.mir` opens a scalar option
before it converts.

`[E-OPT-CAST-001]` still refuses `o as i64` for an option that HIR knows by its
declared type. It never fired for these four builtin reads.

Not repaired here: enum and text elements and casts to `text` or a unit type, see
`native_cast_of_optional_read_other_kinds_wrong_2026-12-24`.

A kept `x.?` (`val found = number.?`) is the option, so `found as bool` is refused
with `[E-OPT-CAST-001]` (ruling of 2026-12-26; before, it was "present and not 0").
Write `number.is_some()` for presence, or `(number ?? 0) != 0` for the old meaning.

Test: `test/01_unit/compiler/mir/optional_read_cast_native_spec.spl`.
