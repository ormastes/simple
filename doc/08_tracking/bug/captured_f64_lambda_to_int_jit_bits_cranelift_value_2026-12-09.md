# Captured f64 in a lambda: `.to_int()` / `as i64` wrong on Cranelift JIT and native

Status: OPEN, P2 (db row `BUG-CAPTURED-F64-LAMBDA-TO-INT-JIT-CRANELIFT-20261209`).
Found 2026-12-09 in the review of the LLVM float -> int fix
(`llvm_f64_to_int_returns_ieee_bits_2026-12-09.md`), lane
`work/llvm-f64-to-int-20261209`.

## Repro

```simple
fn main():
    val cap = -8.7
    val cl = \z: cap.to_int() + z
    print "capture {cl(1)}"
    val cl2 = \z: (cap as i64) + z
    print "capture_cast {cl2(1)}"
```

| lane (seed `--features llvm`, aarch64) | output |
|---|---|
| interpreter (`SIMPLE_EXECUTION_MODE=interpret`) | `capture -7`, `capture_cast -7` |
| Cranelift JIT (default `run` lane) | `capture -4602284754205251993` (twice) |
| Cranelift native + C bundle | `capture <value:0x37674359>`, `capture_cast <value:0x37677cd9>` |
| LLVM native + C bundle | `capture -7`, `capture_cast -7` |

-4602284754205251993 is the bit pattern of -8.7 plus 1: the JIT reads the
captured f64 as its raw bits and converts nothing. Cranelift native yields a
runtime value word that prints as `<value:...>`. The uncaptured forms (local,
param, field, element) are correct on every lane; see the native matrix
`test/fixtures/native/f64_to_int_matrix/`.

## Not yet diagnosed

Start with how the closure body types its captured slot: the capture load
probably reaches the numeric cast untyped (or typed as the boxed capture
word), so the Cranelift cast never takes the float path.
