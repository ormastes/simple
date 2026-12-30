# Seed: a struct handed to an imported function is copied with everything below it

**Status:** CLOSED (2026-12-27, verified on fresh release/1.0.0 Rust seed 05ac1480c927 at f6ed6be52b3)
**Date:** 2026-12-26

`val b: B = q[0]` followed by `stmt_count(b)` copies `b` with all its lists when `stmt_count` is in another file. Nobody writes
to `b` or `q`. When the function is in the same file and only reads, there is no copy. The rule is `foreign_callee` in
`expr_hits` (`src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`): a callee that this file does not define counts as a write.

Test program: `test/fixtures/compiler/struct_hand_on/main.spl`, built with the seed's `native-build`. Calls of the copy helpers per function:

| form | copy |
|---|---|
| name bound to an element, handed to an imported function | yes |
| a field of such a name handed to an imported function | yes |
| such a name handed to a local function that passes it on to an imported one | yes |
| such a name handed to a local function that only reads | no |
| the element itself handed over, without a name | no |
| a parameter handed to an imported function | no |

What it costs is not measured for this rule alone. What is known about the compiler that the seed builds:

- An early profile of lowering the module `hir_codec` to MIR counted about 4.2 GB of 12.4 GB of heap in the copy helpers. It has no callers.
- A later run, stopped at 7 GB, has callers: 1,953 MB of such copies were live. 958 MB of them were started by one function,
  `copy_struct_arg_for_generic_param_v1`. Those have another cause: the function stored a record in an optional. That is repaired on
  its own in the source. The next one, `compute_struct_return_releases_v1`, started 201 MB; the others up to 52 MB each.
- The whole Stage 2 binary calls the helper that copies an expression with all its parts from 6,845 places.

How many of these calls go to imported functions has not been counted.

Next: a summary per imported function that says which parameters it only reads and does not keep. A function without a summary, or one
reached through a function value or a trait, keeps the copy. The summary has to be part of what the build keys on.
