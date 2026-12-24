# A `[u8]` read outside the array gives 0 in native code

**Status:** OPEN (P1)

`xs[i]` with `i >= xs.len()` on a `[u8]` gives 0 in native code. Every other
element type stops there, and so do the interpreters for `[u8]`.

| read, `xs = [1, 2, 3]` | seed interpreter, seed JIT, rc.78 interpreter | native (LLVM) |
|---|---|---|
| `xs[3]` | stops: array index out of bounds | 0 |
| `xs[-1]` | 3 | 3 |
| `xs[-4]` | not run | 0 |

**Decision 36:** the stop holds for `[u8]` too; 0 is the contract of
`rt_bytes_u8_at` for its direct callers, not of the index expression. Two steps,
because a scanner may lean on the 0.

## Step 1: count (written)

Out of range is `i < -len` or `i >= len`. LLVM code prints one line on standard
error for each place that reads there, at most 200 places in a program. The value
does not change. A negative index down to `-len` counts from the end and is
allowed; such a place is listed under its own tag, with its own limit.

    [W-U8-READ-PAST-END] at at a.spl:3:5: a [u8] read outside the array gives 0
    [N-U8-NEGATIVE-INDEX] at at a.spl:3:5: a negative index of a [u8] counts from the end

A place is shown once for each kind. The count is in the branch that already left
the inlined read (`simple.dense.u8_at`), so a packed read in range has no extra
work. `[v; n]` arrays keep a `[u8]` in word slots; their reads still go through
the runtime, after one comparison with the length.

A binary counts itself when the compiler that BUILT it has this change: the
first one is the Phase 3 that such a Stage 2 builds. Run it and collect the lines:

    grep -h '\[W-U8-READ-PAST-END\]' <logs> | sort -u

Not counted: Cranelift, builds with debug information or XRay, targets other
than hosted x86_64 and aarch64, and direct calls of `rt_bytes_u8_at`.

## Step 2: stop (open)

After the places in our own source are repaired: the bounds stop of the other
arrays for a `[u8]` index on LLVM and Cranelift, for `i < -len` and `i >= len`
only.
