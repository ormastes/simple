# Wave 3 Lane 29 Closure Evidence — `simpleos_32bit_enum_new_id_width_mismatch_2026-12-23`

- **Bug ID:** `simpleos_32bit_enum_new_id_width_mismatch_2026-12-23` (P1)
- **Classification:** `common` / `simpleos` / `verification` / `reviewed`
- **Disposition:** `fixed` (`allowed_common_global`)
- **Date:** `2026-12-23`
- **Base SHA (`ormastes/simple` `release/1.0.0`):** `a39bf236b4c4c750e7a58e7e5457d76c6408b63f`
- **Upstream fix (`ormastes/simple`):** PR `#19712` (`a04cea420e99338ab9d762a9996f8b495a331188`)
- **Forward-port (`ormastes/simple-os`):** PR `#85` (`ea2d63e5e1b172116ba1005f60484b42582713c9`)

## Verification Summary (linux_aarch64)

1. `test/01_unit/os/kernel/boot/x86_64_boot_option_match_contract_spec.spl`: **2/2 PASS** (`--mode=interpreter`, `RC=0`).
2. `test/01_unit/os/kernel/boot/baremetal_32bit_enum_abi_prevention_spec.spl` (new prevention spec): **2/2 PASS** (`--mode=interpreter`, `RC=0`), asserting:
   - `int32_t` ID parameter types on `rt_enum_new` and `rt_enum_new_none` in both `x86_32` and `arm32` `baremetal_stubs.c`
   - unsigned 64-bit extension `(RuntimeValue)(int64_t)e->discriminant` in `rt_enum_discriminant`
   - `rt_is_none_variant`, `rt_unwrap_or_self`, and `x86_32` `rt_enum_id`
   - `sh test/01_unit/os/kernel/boot/baremetal_rt_option_match_contract_test.shs x86_32`: PASS
   - `sh test/01_unit/os/kernel/boot/baremetal_rt_option_match_contract_test.shs arm32`: PASS
   - `clang --target=i686-unknown-none-elf -ffreestanding -fno-builtin -fsyntax-only`: PASS (0 errors/0 warnings)
   - `clang --target=armv7-none-eabi -ffreestanding -fno-builtin -fsyntax-only`: PASS (0 errors/0 warnings)
3. Forward-port merged into `ormastes/simple-os` `main` via PR `#85` (`ea2d63e5e1b172116ba1005f60484b42582713c9`), where both `i686`/`armv7` freestanding clang checks and `baremetal_rt_option_match_contract_test.shs` (`x86_32` and `arm32`) passed and `rt_black_box` was preserved.

## Note

- Full `x86_32`/`arm32` kernel boot remains outside this host's toolchain (requires LLVM-enabled cross-seed); all ABI contract checks and cross-target syntax checks pass.
