# Native: a wide integer of a `list` in an i32 place is shredded, and `**` refuses floats

**Status:** OPEN (P2)
**Date:** 2026-12-24

`d: list`, measured on `work/rel100-list-any-land-c21f` with lowering, clang and the C runtime:

| Program | Native | Interpreter |
| --- | --- | --- |
| `val b: i32 = d[0]` on `[4611686018427387905]` | -378827942 | 1 |
| `d[0] ** d[1]` on `[1.5, 2.0]`, `d[0] ** 2` | stops: "list element is not an integer" | 2.25 |

- The narrow integer types shift the word by 3 in place (`decode_runtime_value`). An integer above 2^60 is in a box, and the shift
  cuts the address of the box. Decode as i64 first, then narrow.
- `**` decodes both operands as integers. `*`, `+` and `-` ask the runtime.

300 into u8 (44) and 5000000000 into i32 (705032704) are the same in native code and in the interpreter.
