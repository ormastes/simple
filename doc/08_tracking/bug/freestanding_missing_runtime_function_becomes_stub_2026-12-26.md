# A freestanding build turns a missing runtime function into a stub that answers 0

**Status:** FIXED (P2)
**Date:** 2026-12-26

With `SIMPLE_ALLOW_FREESTANDING_STUBS=1`, the Rust seed gives every runtime function that a freestanding link lacks a weak body
that returns 0. The program links, and a call answers nil instead of stopping. For a list copy that means the copy is
silently none. By the decision of 2026-12-04 a call to a function that is not there is an error, never nil.

A guard exists: `check_fabricated_stub_ratchet` in `src/compiler_rust/compiler/src/pipeline/native_project/stubs.rs`.

- An entry with rows in `config/freestanding_fabricated_stub_baseline.sdn`: a name that is not listed fails the link.
- An entry without any row: a warning only, unless `SIMPLE_STRICT_FABRICATED_STUB_RATCHET=1` is set.

So the gap is a freestanding entry that nobody measured yet, and the names already in the baseline of the others. By reading; not run.

Next: a stub that stops the program and names the function, in place of the body that returns 0. Then the entries without rows
need no baseline to be safe. The hand-written stubs of the arm32 and 32-bit x86 kernels already do this (d07cf09f071).
