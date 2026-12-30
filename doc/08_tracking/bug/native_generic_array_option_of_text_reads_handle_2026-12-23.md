# Native: `d.first() ?? other` on `[T]` gives a raw handle for text and f64

**Status:** CLOSED 2026-12-25 (native build with the rc.83 compiler right, S2C without the repair wrong; `doc/08_tracking/evidence/vpclean_r3a_2026-12-25.md`)
**Date:** 2026-12-23

```
fn first_or<T>(d: [T], other: T) -> T:
    d.first() ?? other
print "{first_or(["ab", "cd"], "z")}"     # native: a number such as 193740606155953
```

`first`, `last` and `get` build an Option in the one erased body. The element was decoded as an integer there; it now keeps its tagged
word, which makes u8, u64 and i64 right (200 was 25). For text and f64 the unwrapped payload still prints as a raw handle.
Measured with this tree's lowering and the C runtime; the seed gives the values. `d[i]` on `[T]` is right for every type.

## 2026-12-23: verified fixed in source by `1190558364b`

`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:11653` now keeps erased `TypeParam` `NullCoalesce` payloads
tagged. Verified end-to-end on `linux_aarch64` (tip lowering run by the seed, LLVM IR linked with tip C runtime):
- `test/01_unit/compiler/50.mir/generic_array_option_coalesce_tagged_spec.spl`: 4/4 PASS
- `test/01_unit/compiler/mir/generic_array_option_native_repro_spec.spl` +
  `test/fixtures/compiler/generic_array_opt/main.spl`: 1/1 PASS (`txt_first ab`, `txt_last cd`, `txt_get cd`,
  `txt_empty z`, `f64_first 1.5`, `f64_last 2.5`, `f64_get 2.5`, `i64_first 200`, `u64_first 4294967297`).

Rebuilt Stage-2 binary verification remains pending before closure.
