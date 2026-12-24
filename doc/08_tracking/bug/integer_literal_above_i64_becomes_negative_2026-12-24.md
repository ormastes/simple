# An integer literal above the largest i64 becomes negative

**Status:** open. **Severity:** P2. **Date:** 2026-12-24

```simple
val b = 9223372036854775808
print "{b} {b < 0}"
```

| Lane | Output |
| --- | --- |
| interpreter, JIT, native (seed) | `-9223372036854775808 true` |
| native (rc.78) | `-9223372036854775808 true` |

With a known type, `val c: u64 = 18446744073709551615`, the value is right in all four. So is `18446744073709551615u64`.

As an index the literal is -1: `xs[18446744073709551615]` reads the last element in the interpreter, on the JIT and in native code of the
seed. Native code of rc.78 stops there with index -1.

The seed's lexer keeps the 64 bits when the number does not fit into an i64 (`parse_integer_digits`). A repair belongs to the
language in all lanes: an error, or the type u64, when no unsigned type is known for the literal.
