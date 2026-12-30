# Seed: a stored nil or None read by `last()` goes into a plain `i64` place without a stop

**Status:** OPEN (P2)

```simple
fn main():
    var xs: [i64?] = [nil]      # the same with [None]
    val p: i64 = xs.last()
    print "passed"
```

| Lane | Stored nil | Stored None |
|---|---|---|
| Seed, default `run` | "passed", exit 0 | "passed", exit 0 |
| Seed, `SIMPLE_EXECUTION_MODE=interpret` | "passed", exit 0 | "passed", exit 0 |
| Self-hosted interpreter (source run by the seed) | stops: "unwrap called on None" | stops: "unwrap called on None" |

The stop for a stored nil is new with work/stored-nil-stops-20261224; the stop for a stored `None` is older.
`interpreter_none_arm_first_spec.spl` pins both on the interpreter. An absent value must stop at a plain place
(owner rule: nil only in unsafe code, never widened).

## Evidence

2026-12-24: seed bin/local/simple, 58,280,120 bytes, 2026-12-16. A newer seed, native code, and `first` and
`pop` on the seed were not run. The cause is not located.
