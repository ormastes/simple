# `a + b` in a generic body is wrong outside ±2^60

**Status:** VERIFICATION PENDING (P1)
**Date:** 2026-12-23

`fn sum<T>(a: T, b: T) -> T: a + b` in native code: `sum(2^60, 2^60)` gave 49577162760622 and `sum(2^60 - 1, 1)` gave -2^60.

## Cause

The generic body called `rt_any_add`. Its C form keeps a raw-word ABI: for two integers it returns `left + right`. That is right for two small tagged integers whose sum fits the 61 bit payload. A value outside ±2^60 is a heap box, so the sum of two boxes is the sum of two addresses, and a sum that leaves the payload wraps.

## Fix

`lower_erased_dynamic_binop_v1` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`) calls `rt_tagged_add` for `+`. Both operands there are proven tagged words, which is the contract of `rt_tagged_add`; it adds at 64 bits and boxes a wide result. The symbol exists in the C runtime, the Rust runtime and the Simple runtime (`core_string.spl`), so no runtime changed.

`-` and `*` were already right at the same limits: `rt_any_sub` and `rt_any_mul` decode both words and box the result with `rt_value_int`.

## Results

`test/fixtures/repro/rel100_value_gaps/generic_add_wide.spl`, 16 answers, HIR interpreter against LLVM IR linked with the C runtime (`irprobe.sh`):

- before: answers 0, 1, 6, 7 and 15 wrong (`49577162760622 -9223173728203726063 .. 198308651066521 0 .. -1152921504606846976`);
- after: all 16 equal the interpreter, including a `u64` sum past 2^63, `f64` and text.

## Not fixed

- The other `rt_tagged_add` call site (`Any + Any`) refuses to emit the call unless `SIMPLE_NATIVE_RUNTIME_BUNDLE` names a core C runtime. The generic body has no such gate: the symbol is defined in `runtime_native.c`, in the Rust runtime and in `core_string.spl`. Only LLVM IR linked against the core C archive was run; a Cranelift build and a link against another runtime bundle are not verified.
- `src/os/kernel/arch/riscv64/boot/freestanding_runtime.c` defines `rt_any_add` and not `rt_tagged_add` (nor `rt_any_sub` and `rt_value_int_wide`, which generic bodies already call). A kernel that links only that file and has `+` on a bare `T` will not link. The directory is frozen, so the site is listed here.

## Verification

- `test/01_unit/compiler/mir/generic_body_operators_spec.spl` "calls the run-time operator in the body": red without the fix, green with it; without the fix 12 of the 14 cases fail, 7 of them only because the spec's stand-in runtime defines `rt_tagged_add` in place of `rt_any_add` (the C entry of that spec stands in for the runtime, so the wide values are shown by the probe above).
- Pending: the reproducer on a self-hosted compiler built from this source.
