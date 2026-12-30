# Native code stops with E-MIR-TYPE-Any for a nested optional f32

**Status:** OPEN (P2)
**Found:** 2026-12-24, review 82 of `work/rel100-f32-literal-c21f` (programs in `fx82/` of the review)

## What happens

`val o: f32?? = 0.1`: native lowering stops with E-MIR-TYPE-Any; the interpreter runs and keeps the f64 bits. Review 82, fx82/b4d.spl and k2.spl. Same on the base.

## Repair

Not done.
