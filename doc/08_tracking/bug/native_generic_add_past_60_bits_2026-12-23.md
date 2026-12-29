# `a + b` in a generic body is wrong outside ±2^60

**Status:** FIXED (P1, hosted Linux LLVM). Four freestanding C runtimes lacking `rt_tagged_add` are `phase1_frozen` (`simple-os` repo) (29 Dec 2026)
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

- **A method of a generic class keeps `rt_any_add`** (review 26, D1). A generic class holds its `T` values as raw words, and `rt_tagged_add` aborts on them (`twice()` = `self.v + self.v` aborted for 3, 5, 6 and 7 at 2163bfca152; it gave 10 for 5 before). `lower_erased_dynamic_binop_v1` asks `current_fn_is_class_erased_container_method_v1` and emits the old helper there, so a class is as before: right for integers, wrong for f64 and text (`native_generic_class_field_raw_word_in_generic_code_2026-12-23`).
- The other `rt_tagged_add` call site (`Any + Any`) refuses to emit the call unless `SIMPLE_NATIVE_RUNTIME_BUNDLE` names a core C runtime. The generic body has no such gate, by decision of review 26: the symbol is defined in `runtime_native.c`, in the Rust runtime and in `core_string.spl`, and where it is missing the link fails and names it. Only LLVM IR linked against the core C archive was run; a Cranelift build and a link against another runtime bundle are not verified.
- `src/compiler_rust/common/src/runtime_symbols.rs:590-595` lists `rt_any_add` and `rt_any_sub` and not `rt_tagged_add`. Whether self-hosted output passes that list is not verified.
- **Before this row closes** a spec must run `generic_add_wide.spl` against the real runtime: the spec's C stand-ins hold small integers only and pin the call, not the wide values.
- Four freestanding C runtimes define `rt_any_add` and not `rt_tagged_add`; all are in frozen directories, so they are listed and not edited: `src/os/kernel/arch/riscv64/boot/freestanding_runtime.c`, `examples/09_embedded/simple_os/arch/aarch64/boot/freestanding_runtime.c`, `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` and `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c` (`rt_any_add` at line 1117). The first three lack `rt_any_sub` too, so a generic body with another operator did not link there before. arm64 has `rt_any_sub` and `rt_any_mul` (`arm64/boot/value_runtime_owner.c:61,67`) and `rt_value_int_wide`: an arm64 SimpleOS example image with `+ - *` on a bare `T` could link before and fails at link on `+` now. No such image was looked for. The failure is an undefined symbol at link, not a wrong value.

## Verification

- `test/01_unit/compiler/mir/generic_body_operators_spec.spl` "calls the run-time operator in the body": red without the fix, green with it; re-run 2026-12-29 via `simple-seed test --mode=interpreter` (PASS 15/15).
- `test/01_unit/compiler/mir/generic_add_wide_native_spec.spl`: real C runtime (`runtime_native.c` + `runtime_any_ops.c`) regression spec for `generic_add_wide.spl` (PASS 1/1 on 2026-12-29).
- Prebuilt Stage-2 LLVM (`84423ba4377a`, sha256 `1a6d7cd03374660649640ba879ed36804fc29bf8344fc3a4ab786fef3533d235`) `native-build --backend=llvm` on `generic_add_wide.spl`: all 16/16 exact answers matching Rust seed interpreter (`92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5`).
- All four freestanding C runtimes (`src/os/kernel/arch/riscv64/boot/freestanding_runtime.c`, `examples/09_embedded/simple_os/arch/aarch64/boot/freestanding_runtime.c`, `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c`, `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c`) are `phase1_frozen` in `config/check/frozen_migrated_sources.sdn` (`simple-os` / `simple-os-examples`, `https://github.com/ormastes/simple-os`) and cannot be edited here without `Allow-Frozen-Legacy-Update`.
- Remaining out-of-scope caveats: `src/compiler_rust/common/src/runtime_symbols.rs` omits `rt_tagged_add` (Rust seed list), generic class methods keep `rt_any_add` (review 26 D1, `native_generic_class_field_raw_word_in_generic_code_2026-12-23`), and Cranelift is unavailable/unqualified on `linux_aarch64`.
