# LLVM native: `f64.to_int()` and `x as i64` return the raw IEEE-754 bits

Status: OPEN, P1 (db row `BUG-LLVM-F64-TO-INT-RETURNS-IEEE-BITS-20261209`).
Found 2026-12-09 while extending the index-source matrix for
`llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md`.

## Repro

```simple
fn main():
    val fl = 8.7
    print "toint={fl.to_int()} cast={fl as i64}"
```

| lane | output |
|---|---|
| interpreter, Cranelift JIT, Cranelift native | `toint=8 cast=8` |
| LLVM native + C bundle | `toint=4621087282649523814 cast=4621087282649523814` |

4621087282649523814 is the bit pattern of 8.7. As a result,
`ts.get(fl.to_int())` gives None on LLVM.

Measured on aarch64 Linux with three seeds: the parent of #15669
(`7236c39c0b6`), release/1.0.0 `f49dc387f90`, and
`work/cranelift-inline-get-20261209`. All three give the same output, so
neither #15669 nor the Array.get fix caused it. The closest record is the
chained `x.ceil().to_i64()` bug,
`float_method_chain_to_i64_returns_bits_2026-11-24.md`, which covers
JIT/Cranelift and is fixed. This one is the plain bound-local form on LLVM.

## Not yet diagnosed

Start with the LLVM lowering of `Cast { from_ty: F64, to_ty: I64 }` and of
`MethodCallStatic f64.to_int`. Check whether the source vreg is typed F64 in
LLVM `build_vreg_types` when it comes from a `val` of an unannotated float
literal.
