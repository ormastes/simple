# Empty needles in seed text.count

**Status:** FIXED (P2). Projected from the recorded tracker disposition.

The C split helper returns one part per scalar for an empty delimiter.
Subtracting one from its array length returned 1 for é🙂 and -1 for empty
text. The direct JIT helper also omitted the final boundary.

MIR now evaluates both operands once, checks the byte length of the needle
and returns the Unicode scalar count plus one when the needle is empty.
Nonempty needles retain the original non-overlapping count paths. The
fresh-text release proof covers the two branches at their common join.

## Linux x86_64 evidence

From src/compiler_rust run

    cargo test --offline -p simple-compiler --test array_last_index_of_jit text_count

The interpreter printed 2, 3, 1. A Cranelift executable linked to a verified
C archive printed 2, 1, -1 before the fix and 2, 3, 1 after. Dynamic JIT
inputs covered overlaps, empty strings and decomposed text. Two Simple
examples covered scalar boundaries and single evaluation of the needle.

After the JIT ownership adjustment, the trimmed-input test found a single
rt_string_release_fresh call for each temporary and returned the expected
values on both branches. A native control at 380d7ee29b90 used the same
count_trimmed function with space-padded inputs aaaaa and aa, é🙂 and a
space, then two spaces as separate one-space operands. It printed 2, 3, 1.
The receipt names that final source revision and the verified archive digest.

The shared seed lowering precedes target selection. AArch64 qualification
and the separate pure compiler implementation remain independent.
