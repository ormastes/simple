# Native code does not fill in a default argument left out by another module (2026-12-29)

**Status:** open in the compiler; every style-cascade call now passes all arguments. **Severity:** P1 (silent wrong value).
**Found by:** the first web preview of the natively built Simple Office.

## Symptom

```
[simple-runtime][error] rejected invalid array handle before dereference; probable compiler/FFI ABI mismatch
```

`compute_styles(nodes, rules, child_index, trace, vector, w, h)` leaves out the
last parameter, `state_bits: [i32] = []`. In the caller's machine code (arm64)
nothing is stored in `x7`, so the callee reads what the register held. The
runtime rejects a value that is no array and treats it as empty. A register
that happens to hold a live array would switch on `:hover` and `:focus` rules
at random. Callers that also left out the viewport passed garbage numbers,
which nothing rejects.

The interpreter and the seed JIT fill the default in.

## Workaround in place

All calls of `compute_styles`, `compute_styles_with_material` and
`compute_styles_with_buckets` pass every argument, pinned by
`test/01_unit/browser_engine/compute_styles_full_arguments_prevention_spec.spl`.

## To fix

Fill trailing defaults at the call site from the callee's interface when the
callee is in another module, or refuse to compile the call. Related:
`native_trailing_default_param_guard_three_stage_red_2026-08-17.md`,
`native_extension_method_default_argument_2026_10_04.md`.
