# Native LLVM enum payload precision

[System spec](../../../../test/03_system/compiler/enum_f64_payload_precision_spec.spl) · [Native fixture](../../../../test/03_system/native/enum_f64_payload_precision.spl)

The test compiles the fixture with the configured Simple compiler and the LLVM
backend. Set `SIMPLE_BIN` to the self-hosted executable when it is outside
`bin/simple`. The test uses the Unix `env` command and requires a native linker.

1. Remove any prior output for the current process. Build a fresh executable
   with stub fallback disabled. A failed build or missing output fails the test.
2. Run the executable. It passes three doubles through an enum constructor
   and a pattern match. The test removes its executable after the run.

| Exit code | Meaning |
| --- | --- |
| 30 | All three values survived the round trip |
| 40 | The positive fraction 0.1 changed |
| 41 | The whole number 2.0 changed |
| 42 | The negative fraction -0.1 changed |

The [unit spec](../../../../test/01_unit/compiler/codegen/enum_f64_payload_precision_spec.spl)
also inspects the generated IR. Its constructor operand carries
`MirCallOrigin.Runtime` so the backend uses the declared runtime signature.
