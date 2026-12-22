# Wave 3 Lane 16 — 3 P1 Rust-Seed Bugs Closed (`2026-12-22`)

- **Host:** `linux_aarch64`
- **Source SHA:** `281ffe32a40cd575a29b23fbd61797b1e33b0a72`
- **Rebuilt Rust seed (`--release --features llvm`, LLVM 23.1.0):** `54b8a10607f0438d74ca022099a329fcb4dd664d05558f03435d5aff7665750b`
- **Baseline Dec-16 Rust seed:** `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
- **Source edits:** none (all three fixes were already landed on `release/1.0.0`)

## Summary

| Bug ID | Severity | Prior Status | Verdict | Reproducer Spec | Prevention Spec |
|---|---|---|---|---|---|
| `float_slot_assign_width_mismatch_2026-12-22` | P1 | `verification_pending` | `closed` (`allowed_common_global`) | `test/01_unit/compiler/jit/float_slot_assign_width_spec.spl` | `test/01_unit/compiler/jit/float_slot_assign_width_prevention_spec.spl` |
| `compiled_optional_len_wrong_value_2026-12-22` | P1 | `open` | `closed` (`allowed_common_global`) | `test/01_unit/compiler/jit/compiled_optional_len_repro_spec.spl` | `test/01_unit/compiler/jit/compiled_optional_len_prevention_spec.spl` |
| `interp_static_new_named_args_bound_by_position_2026-12-22` | P1 | `open` | `closed` (`allowed_common_global`) | `test/01_unit/compiler/interpreter/interp_static_new_named_args_repro_spec.spl` | `test/01_unit/compiler/interpreter/interp_static_new_named_args_prevention_spec.spl` |

## Rust Tests (`--release -p simple-compiler --features llvm`)

| Test | Result |
|---|---|
| `tests/float_assign_store_width.rs` | `4 passed; 0 failed` (`0.00s`) |
| `codegen::llvm::backend_core::tests::f32_global_initializer_is_stored_as_its_f64_word` | `1 passed; 0 failed` (`0.00s`) |
| `hir::lower::tests::expression_tests::len_and_length_on_optional_are_rejected_while_unwrapped_forms_lower` | `1 passed; 0 failed` (`0.01s`) |
| `tests/interpreter_constructor_test.rs` (`static_new_and_make_preserve_named_argument_binding`) | `1 passed; 0 failed` (`0.01s`) |

## Four-Lane Positive Probes (Rebuilt Seed `54b8a10607f0`)

All 12 positive probe runs produced byte-identical output with exit code `0`:

| Probe | Expected | `interpreter` | strict `jit` | `cranelift` native | `llvm` native |
|---|---|---|---|---|---|
| `float_probe.spl` | `global=5.0 local=3.5 wide=2.5 acc=1.0 if=4.0 match=5.0` | match (`rc=0`) | match (`rc=0`) | match (`rc=0`) | match (`rc=0`) |
| `opt_len_unwrap.spl` | `olist_bang=8 olist_method=8 text_bang=11 text_method=11` | match (`rc=0`) | match (`rc=0`) | match (`rc=0`) | match (`rc=0`) |
| `static_new_probe.spl` | `new=105 rev=207 mix=309 make=105 dur=2592005000042` | match (`rc=0`) | match (`rc=0`) | match (`rc=0`) | match (`rc=0`) |

## Negative Optional-Len Probes (Rebuilt Seed `54b8a10607f0`)

All 18 negative probe runs exited with `rc=1` and emitted the `SIMPLE_JIT_STRICT: no method ... on Option<..>` diagnostic (`Option<..>` count = 2 per run):

| Case | strict `jit` | `cranelift` native | `llvm` native |
|---|---|---|---|
| `len(o)` (`o: [i64]?`) | `rc=1` | `rc=1` | `rc=1` |
| `o.len()` (`o: [i64]?`) | `rc=1` | `rc=1` | `rc=1` |
| `o.length()` (`o: [i64]?`) | `rc=1` | `rc=1` | `rc=1` |
| `o.len` (`o: [i64]?`) | `rc=1` | `rc=1` | `rc=1` |
| `o.length` (`o: [i64]?`) | `rc=1` | `rc=1` | `rc=1` |
| `s.len()` (`s: text?`) | `rc=1` | `rc=1` | `rc=1` |

## Simple Spec Before/After Matrix

| Spec | Dec-16 Seed (`8fa24ec3f70f`) | Rebuilt Seed (`54b8a10607f0`) |
|---|---|---|
| `test/01_unit/compiler/jit/float_slot_assign_width_spec.spl` | `0/2 FAIL` | `2/2 PASS` |
| `test/01_unit/compiler/jit/float_slot_assign_width_prevention_spec.spl` | `2/2 PASS` | `2/2 PASS` |
| `test/01_unit/compiler/jit/compiled_optional_len_repro_spec.spl` | `0/2 FAIL` | `2/2 PASS` |
| `test/01_unit/compiler/jit/compiled_optional_len_prevention_spec.spl` | `2/2 PASS` | `2/2 PASS` |
| `test/01_unit/compiler/interpreter/interp_static_new_named_args_repro_spec.spl` | `1/2 FAIL` | `2/2 PASS` |
| `test/01_unit/compiler/interpreter/interp_static_new_named_args_prevention_spec.spl` | `2/2 PASS` | `2/2 PASS` |
