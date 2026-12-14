# JIT never frees a holder's replaced array copy

**Filed:** 2026-12-13 (lane sub4-seedarr, Fable ruling (c) on seed_shares_stored_arrays_value_semantics_2026-12-13)
**Status:** fixed for the two reported JIT cases
**Area:** Rust seed MIR lowering / JIT runtime (`src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`, array release)

When a stored array source is written in place after the store, the store
makes a private `rt_array_copy` (`stored_array_copy.rs`), which value
semantics require. A holder that is overwritten on the next loop iteration
drops its previous copy. On the JIT lane nothing frees that copy, so the
memory grows with the number of iterations:

```
struct S:
    buf: [i64]
    n: i64

fn main() -> i64:
    var b = [0; 4096]
    var st = S(buf: [0], n: 0)
    for i in 0..65536:
        b[0] = i
        st = S(buf: b, n: i)
    print "n={st.n} b0={st.buf[0]}"
    0
```

Measured 2026-12-13 on the JIT, `/usr/bin/time %M`:

| seed | RSS |
|---|---|
| deployed (shares, so `st.buf` follows later writes to `b`) | 29.2 MB |
| #16705 (copy every store) | 2140.4 MB |
| sub4 write-analysed copies | 2140.1 MB |

The fix needs the lowering to free the replaced holder copy when the holder
is overwritten and the copy has no other holder. For example, extend
`array_move::field_release_structs` or block release to copies planned by
`stored_array_copy.rs`.

The `h_tempdead` shape is part of the same class: a literal passed to a
callee, then the source written, makes one copy per call. Measured
651 MB deployed vs 1286 MB at 4096 elements x 20000 calls.

## 2026-12-13 — Replacing a private holder

The JIT now records literal field sites that receive a planned scalar array
snapshot. The existing escape analysis must establish private buffers for
every write to a single value-struct binding. The new path excludes direct
array field writes. After evaluating the replacement, the JIT checks the
previous object's creation token before reading and releasing its fields.

In the Linux x86_64 compiler-library JIT, 2,048 replacements of 4,096-element
buffers retained 67,141,664 auxiliary bytes before the fix. The initial fix
retained 65,536 bytes. A 65,536-iteration probe retained the same 65,536
bytes and reached 38,672 KiB peak RSS. The regression suite is
`src/compiler_rust/compiler/tests/jit_replaced_array_holder.rs`.

## Temporary holder

For h_tempdead the callee only projects an independent i64 field. MIR
can share the source buffer for that single call when the literal builds
a known value struct without an injected constructor. Returning a buffer,
forwarding the holder and injected construction still require copies.

Before this change 2,048 calls retained 67,141,632 auxiliary bytes.
The Linux x86_64 Cranelift JIT probe at 3390cd8314dc used the test above
with the scalar projection loop extended to 20,000 calls and the expected
sum adjusted to 199,990,000. It retained 32,768 bytes and peaked at
59,704 KiB RSS. Four focused MIR checks and two Simple examples passed.
The probe linked the compiler library directly with exported runtime
symbols. The separate shared-library link exceeded the disk quota.
