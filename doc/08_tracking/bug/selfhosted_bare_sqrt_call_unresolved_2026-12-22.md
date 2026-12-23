# Self-hosted compiler: `sqrt(x)` is an unresolved name

**Status:** CLOSED (P2) 2026-12-23: verified on a Stage 2 that has the fix, see [the evidence](../evidence/bugclose_c2_2026-12-23.md)
**Date:** 2026-12-22

```simple
fn main():
    print("{sqrt(2.25)}")
```

The seed prints `1.5`. The self-hosted compiler refuses the program with `unresolved name: sqrt`.

## Measured on

- rc.78 `simple-runtime` (pure-Simple Stage 2), sha256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`, source `780272508af9a753f63165f34ea8ac3493682e04`, linux aarch64.
- Rust seed sha256 `cd0ff39649dd6eced845d320c41dab1f1576b504d8197a066f65cac1ee3b503b`, source `e5b03157716`.

## Notes

The seed registers `sqrt` as a builtin (`interpreter_eval.rs`, `interpreter_extern/math.rs`). The self-hosted HIR accepts free-form builtins only from `is_interp_builtin_fn` in `expression_support.spl`, which has no math names. `len` had the same gap and was fixed there with a matching redirect to the method form in MIR `lower_call`. Other free-form math builtins of the seed were not tested.

This blocks `f32_shortest_roundtrip_spec.spl` (line 51) on the self-hosted compiler, which `BUG-NATIVE-F32-INTERP-WIDENED-DIGITS-20261209` uses as evidence.
