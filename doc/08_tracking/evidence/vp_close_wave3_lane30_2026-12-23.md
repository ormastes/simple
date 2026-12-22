# Wave 3 Lane 30 Closure Evidence — `simpleos_x86_text_replace_first_match_only_2026-12-23`

- **Bug ID:** `simpleos_x86_text_replace_first_match_only_2026-12-23` (P1)
- **Classification:** `common` / `simpleos` / `verification` / `reviewed`
- **Disposition:** `fixed` (`allowed_common_global`)
- **Date:** `2026-12-23`
- **Base SHA (`ormastes/simple` `release/1.0.0`):** `65a14ee7e7cbfd45e1259520905cc49d6e8adfc2`
- **Upstream fix (`ormastes/simple`):** PR `#19715` (`b5b448d301e1445875e655bc3eff2957817e365b`) and follow-up PR `#19718` (`fd4683d9f0f93c08a128f042a1427e4676006fa0`)
- **Forward-port (`ormastes/simple-os`):** PR `#87` (`8cdae3cbe7867d93fa39e3f750b0a1acf4c7f9e1`)

## Verification Summary (linux_aarch64)

1. `test/01_unit/os/port/simpleos_string_replace_contract_spec.spl`: **3/3 PASS** (`--mode=interpreter`, `RC=0`).
2. `test/01_unit/os/port/simpleos_text_replace_header_prevention_spec.spl` (new prevention spec): **2/2 PASS** (`--mode=interpreter`, `RC=0`), verifying:
   - `baremetal_text_replace.h` keeps overflow-checked replace-all semantics and `rt_string_replace_all` delegates to `rt_string_replace`
   - `x86_64`, `x86_32`, `arm32`, and `riscv64` GHDL boot runtimes include the shared header with no `S2(rt_string_replace)` / `S3(rt_string_replace_all)` stubs
   - freestanding `clang -ffreestanding -fno-builtin -fsyntax-only` passes with 0 errors/0 warnings on all four targets (`x86_64-unknown-none-elf`, `i686-unknown-none-elf`, `armv7-none-eabi`, `riscv64-unknown-none-elf`).
3. Forward-port merged into `ormastes/simple-os` `main` via PR `#87` (`8cdae3cbe7867d93fa39e3f750b0a1acf4c7f9e1`), where all four freestanding clang targets, `baremetal_rt_array_layout_contract_test.shs` (93/93), `baremetal_rt_string_literal_intern_contract_test.shs`, and `simpleos_string_replace_runtime_test.c` (`uint64_t` and `uint32_t`) passed.

## Note

- Prior x86_64 QEMU boot evidence is recorded in PR `#19715`/`#19718` (`a-a-c`, `bbbbbb`, `acac`). Booting `x86_32`/`arm32`/`GHDL` kernels remains outside this host's toolchain.
