# Natively, an absent `i32?` is taken for a value by `if val`

- **Status:** FIXED (P1, verified 2026-12-27 wave1a-vp-verify)
- **Severity:** P1, a wrong value without any message
- **Where:** the self-hosted compiler, native code of 1.0.0-rc.78 (aarch64 Linux).
  The seed (JIT and interpreter) is right.

Optionals of `i8`, `i16`, `i32`, `u8`, `u16` and `u32`. `i64?` is right.

```simple
fn make(n: i64) -> i32?:
    if n < 0: return None
    Some(n as i32)

fn main() -> i64:
    val o = make(-1)
    if val v = o: print "value {v as i64}"
    else: print "none"
    0
```

Expected `none`. Built with `native-build --release` it prints `value 3`: the mark of
the absent value is read as the number.

- **Wrong:** `if val v = o` (also nested, in a lambda, as an expression, through an
  alias), `elif val`, `while val`, `o.?`.
- **Right:** `if val Some(v) = o`, `match`, `??`, `unwrap_or`, `is_some`, `is_none`,
  `== nil`, `?`, and `if val` over `Dict.get` or over `get`, `last` and `pop` of an
  empty list.

Met in `_pdb_v2_decimal_length` of the embedded database: a line of the log whose
length is no number counted as one of length 3. That function gives `i64?` now, and
`test/02_integration/lib/database/pure_database_damaged_log_native_probe.spl` has the
case. Until the compiler is repaired, use `i64?`, or `if val Some(v)`.
