# Programs on the simple-core runtime that need `spl_f64_to_bits` do not link

- Status: open
- Severity: P2
- Found: 2026-12-24, macOS arm64, admitted Stage 2 `26ae7c85553b` (source `afe3fab680b`). Nothing in the cause is specific to macOS; not run elsewhere.

## Symptom

`check-simple-core-runtime-smoke.shs` stops at the managed closure step:

```
Undefined symbols for architecture arm64:
  "_spl_bits_to_f64", referenced from: _array_get_raw, __sffi_core_values_bits_to_f64
  "_spl_f64_to_bits", referenced from: _array_prepare_store_value, __sffi_core_values_f64_to_bits
```

The parts `core_array`, `core_array_query`, `core_enum`, `core_string` and `core_values`
all leave these symbols undefined. Programs on the core-C runtime link, because
`runtime_memory.c` defines both.

## Cause

`external_declare_line` in `core_codegen.spl` returns an inline `bitcast` body for the
two names, but only when their parameter types are recorded. For an extern they come from
`exact_extern_signatures`, and `mir_exact_extern_type_v1` (`module_lowering.spl:368`)
accepts only `i32`, `i64`, unit and pointers. An `f64` parameter or result is refused, so
the call keeps an unknown list and the module gets `declare i64 @spl_f64_to_bits(...)`.

`llvm_direct_extern_abi_spec` passes because it hands the signature to the backend itself.

## Reproduce

```
extern fn spl_f64_to_bits(value: f64) -> i64
fn main(): print "{spl_f64_to_bits(1.5)}"
```

Build with `--backend llvm`. The emitted LLVM text has the `(...)` declaration.

## Fix to consider

Admit `Float(64)` in `mir_exact_extern_type_v1`. That gives every extern with an `f64` a
fixed prototype, on both backends, so it needs a rebuilt Stage 2 and the compiler tests.
