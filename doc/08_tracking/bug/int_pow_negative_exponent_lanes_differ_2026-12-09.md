# Integer `**` with a negative exponent differs across lanes

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-09). P3, **fixed** (2026-12-11, `work/subsystem1-seed-numeric-20261211`).

```simple
fn ip(b: i64, e: i64) -> i64:
    b ** e
fn main():
    print "{ip(2, -1)}"
```

| lane | result |
|---|---|
| interpreter | error `negative exponent not supported for integers` |
| Cranelift JIT / native | 1 (the `imul` loop never runs) |
| LLVM native (`build_int_pow`) | 1, kept equal to Cranelift on purpose |
| `semantics::int_pow` (const-eval) | 0 |

Needs one owner decision (error, 0 or 1) applied to all four sites.
Recorded in `llvm_integer_pow_returns_base_2026-12-09.md`.

## Resolution (2026-12-11)

`doc/02_requirements/language/operators/operators_arithmetic.md`,
`operators_advanced.md` and `doc/07_guide/language/syntax.md` specify integer
`**` only for non-negative exponents (including `x ** 0 == 1`) and leave
negative integer exponents unspecified. Following the interpreter reference
oracle, all lanes now reject a negative integer exponent with
`invalid operation: negative exponent not supported for integers` (float
bases still allow negative exponents):

- `semantics::binary_ops::int_pow` returns
  `BinaryOpResult::error("invalid operation: negative exponent not supported for integers")`
  and uses `wrapping_pow`.
- Added `rt_trap_negative_exponent()` (Rust `runtime/src/value/collections.rs`
  and C twin `src/runtime/runtime_native.c`), which reports the interpreter's
  message and exits 1 (leaving a sandbox via `sandbox_exit::before_fatal`).
- Cranelift `BinOp::Pow` (`codegen/instr/core.rs`) guards `rhs < 0` on a cold
  block before the power loop; LLVM `build_int_pow`
  (`codegen/llvm/instructions.rs`) branches `exp < 0` to the trap and
  `unreachable`. `common_backend.rs` predeclares the trap for `BinOp::Pow`.

Tests: `src/compiler_rust/compiler/tests/int_pow_lane_parity.rs` (including a
subprocess JIT trap check) and
`test/01_unit/compiler/95.interp/interpreter/int_pow_semantics_parity_spec.spl`.

## Self-hosted lanes (2026-12-23)

The admitted Stage 2 S2C (sha256 `e5941fe64de1041f7e8070d40f3bbbfde77055a9f533905aca379902f0840e6b`, source `52511d7e419`) reports the error and exits 1 for a negative
exponent with Cranelift, with LLVM and in `run`. Not closed: `da275f1d48e` rewrote the seed's integer power after the last seed runs, so
the seed lanes need new runs. Results: `doc/08_tracking/evidence/vpclean_l3d_2026-12-23.md`.

## Seed lanes (2026-12-24)

Both specs pass on a seed with `da275f1d48e`. Held until `fe4a45ca310` is on release: it rewrites the JIT power that the parity spec
runs with unsigned exponents. Results: `doc/08_tracking/evidence/vpclean_l3e_2026-12-24.md`.

## Closed (2026-12-24)

The commit named above is `44c981374c2` on release. The parity spec, the value spec and the adapter spec pass on a seed with that change
and `da275f1d48e`; the self-hosted results of 2026-12-23 stand. Results: `doc/08_tracking/evidence/vpclean_l3f_2026-12-24.md`.
