# Wave 3 Lane V2-boot-arm-riscv Verification Evidence (2026-12-26)

- **Worktree / branch**: `work/rel100-sq-V2-boot-arm-riscv-20261226`
- **Verified code/test commit (`source_sha`)**: `686bc2ce826e75dd9f358eebc04d1edbb14edc25`
- **Environment ID**: `linux_aarch64_thor`
- **Upstream reference**: `ormastes/simple-os` read-only mirror at `5aaacf443f4b6a46dd2c4fb6007dede173f720c9`
- **Tooling**: QEMU 8.2.2 (`qemu-system-aarch64`, `qemu-system-arm`, `qemu-system-riscv64`), OpenSBI v1.3 (`opensbi-riscv64-generic-fw_dynamic.bin`), `clang-18`, `ld.lld`, `llvm-nm` from `/home/yoon/.local/simpleos-tools/bin`, host `gcc` (with ASan+UBSan), Simple test runner `/home/yoon/dev/simple/bin/local/simple --mode=interpreter`.

## Summary

- **Closed (10 / 11)**:
  1. `arm32_u64_list_read_decodes_plain_index_2026-12-26` (P2)
  2. `arm64_u32_list_write_refuses_negative_index_2026-12-26` (P2)
  3. `simpleos_arm64_code_at_counts_bytes_2026-12-24` (P2)
  4. `simpleos_arm64_user_range_check_always_refuses_2026-12-23` (P2; upstream `closed`)
  5. `simpleos_arm_array_bounds_checks_2026-12-24` (P1)
  6. `simpleos_refuse_oversize_program_2026-12-24` (P1)
  7. `simpleos_riscv64_boot_files_lack_four_more_functions_2026-12-24` (P2)
  8. `simpleos_riscv64_boot_files_lack_functions_2026-12-24` (P2; upstream `closed`)
  9. `simpleos_riscv64_boot_files_lack_text_functions_2026-12-24` (P1)
  10. `simpleos_slice_copy_arch_2026-12-25` (P1)
- **Kept `verification_pending` (1 / 11)**:
  11. `starfive_clock_runs_at_wrong_rate_2026-12-24` (P2; upstream `verification_pending`) — host DTB clock-rate contract, `starfive_runtime.c` cross-compile, and live OpenSBI QEMU `rdtime` all pass, but closing requires timing on a physical StarFive JH7110 board (unavailable on `thor`).

## Live Baremetal QEMU Results

Standalone freestanding probes linked unmodified `examples/09_embedded/simple_os/arch/{arm32,arm64,riscv64}/boot/baremetal_stubs.c` object files compiled with `clang-18` and linked with `ld.lld`:

1. **ARM32** (`qemu-system-arm -M virt -cpu cortex-a15 -m 256M`):
   `ARM32_PROBE_DONE checks=23 fails=0`
   - Array bounds checks (13/13): `len`, `b0`, `b3`, `b_neg1`, `b_neg4`, `b_neg5`, `b_oob4`, `b_huge`, `b_neg_huge`, `b_nonarr`, `b_get_oob`, `b_get_huge`, `b_get_nonarr`.
   - 4-arg `rt_slice` list copy (10/10): `s1_len/0/1/fresh`, `s2_len/0` (negative indices), `s3_len/1` (step=2), `sbad_nil` (step=0 -> nil), `snot_nil` (non-array -> nil).
2. **ARM64** (`qemu-system-aarch64 -M virt -cpu cortex-a57 -m 1536M`):
   `[arm64-user] program refused: it needs 1073741824 bytes of memory, the limit is 7335936`
   `ARM64_PROBE_DONE checks=37 fails=0`
   - `rt_typed_words_u32_set` / `_at` negative & OOB index checks (7/7).
   - `__simple_rt_string_char_code_at` UTF-8 1/2/3/4-byte code points + OOB/negative (7/7).
   - `rt_arm64_user_as_create` + `rt_arm64_user_as_map_page` + `rt_arm64_user_range_accessible` (10/10: code RO, data RW, past/wrap/kernel refused).
   - Array bounds checks (7/7): `ba_0`, `ba_neg1`, `ba_oob`, `ba_huge`, `ba_neg_huge`, `ba_nonarr`, `ba_get_huge`.
   - `rt_arm_stage_elf64_load_image` oversize 1 GiB segment refusal leaving `elf_dst` untouched (`0xAA`) (2/2).
   - `rt_slice` list copy (4/4: `sl_len`, `sl_0`, `sl_1`, `sl_fresh`).
3. **RISC-V 64 + OpenSBI v1.3** (`qemu-system-riscv64 -M virt -m 256M -bios opensbi-riscv64-generic-fw_dynamic.bin`):
   `RV64_PROBE_DONE checks=35 fails=0`
   - `rt_array_repeat`, `rt_enum_id` (-1), `rt_enum_discriminant` (-1), `rt_free` (6/6).
   - `rt_raw_i64_to_string`, `rt_string_to_int` (-12345), `rt_bytes_u8_at` (0/-1/OOB), `rt_typed_words_u64_at` (6/6).
   - `rt_string_len`, `rt_string_data`, `rt_string_bytes`, `__simple_rt_string_char_code_at` (1/2/3/4-byte UTF-8 + OOB/neg), `rt_string_char_code_at`, `rt_strcat_tagged` (13/13).
   - `rt_array_fill_span`, `rt_array_write_span` (9/9).
   - OpenSBI `aclint-mtimer @ 10000000Hz` + `rdtime` 10ms advance (1/1).

## Host C / Shell Contract Tests & Cross-Compiles

- `CC=gcc sh test/01_unit/os/kernel/boot/arm64_typed_words_u32_set_contract_test.shs` -> PASS (both array layouts, ASan+UBSan)
- `CC=gcc sh test/01_unit/os/kernel/boot/riscv64_rt_array_span_test.shs` -> PASS (ASan+UBSan)
- `CC=gcc sh test/01_unit/os/kernel/boot/riscv64_clock_rate_test.shs` -> PASS (10 checks, 0 wrong, ASan+UBSan)
- `gcc -O2 -Wall -Wextra -fsanitize=address,undefined -fno-sanitize-recover=all -I examples/09_embedded/simple_os/arch/common/boot test/01_unit/os/kernel/boot/arm64_text_code_at_contract_test.c` -> PASS
- `CC=gcc sh test/01_unit/os/kernel/boot/arm64_array_insert_contract_test.shs` -> PASS (both array layouts, ASan+UBSan)
- `sh test/01_unit/os/kernel/boot/text_codepoint_contract_test.shs` -> PASS
- `sh test/03_system/os/program_bounds/program_bounds.shs` -> PASS (3 loaders)
- `sh test/01_unit/os/kernel/boot/baremetal_32bit_extern_width_scan_test.shs arm32` -> PASS (11 declarations match)
- Cross-compiles (`clang-18 -ffreestanding -nostdlib -O2`): `arm64`, `arm32`, `riscv64` (`-mcmodel=medany`), `starfive_runtime.c` all exit 0.
- Strict link: `ld.lld --no-undefined -r rv64_stubs.o rv64_value_abi.o` exits 0.
- `llvm-nm` confirms `rt_arm_stage_raw_image` absent from `arm32_stubs.o` and `arm64_stubs.o`, and all required `rv64` runtime/text/span/`g_rv64_fs_*` symbols present in `rv64_stubs.o`.

## Simple Interpreter Specs (`--mode=interpreter`)

All 20 specs passed (117 executed examples, 0 failures):

- `test/01_unit/os/kernel/arch/arm32_runtime_array_shims_spec.spl`: 7/7 PASS
- `test/01_unit/os/kernel/arch/arm32/runtime_array_shims_u64_at_spec.spl`: 3/3 PASS
- `test/01_unit/os/kernel/memory/arm64_user_range_check_spec.spl`: 3/3 PASS
- `test/01_unit/os/kernel/boot/baremetal_rt_index_of_not_fabricated_spec.spl`: 3/3 PASS
- `test/01_unit/os/kernel/arch/riscv64_boot_runtime_symbols_spec.spl`: 8/8 PASS
- `test/01_unit/os/kernel/arch/arm64_kernel_text_runtime_shims_spec.spl`: 7/7 PASS
- `test/01_unit/os/kernel/arch/riscv32_core_runtime_spec.spl`: 14/14 PASS
- `test/01_unit/os/kernel/arch/x86_32_core_runtime_spec.spl`: 9/9 PASS
- `test/01_unit/os/kernel/boot/text_codepoint_contract_spec.spl`: 1/1 PASS
- `test/01_unit/os/kernel/boot/arm64_boot_array_insert_contract_spec.spl`: 1/1 PASS
- `test/01_unit/os/kernel/arch/arm64_runtime_value_shims_spec.spl`: 6/6 PASS
- `test/01_unit/os/kernel/arch/riscv64_kernel_runtime_shims_spec.spl`: 4/4 PASS
- `test/01_unit/os/kernel/boot/baremetal_32bit_extern_width_prevention_spec.spl`: 2/2 PASS
- `test/01_unit/os/kernel/boot/riscv_qemu_heap_policy_contract_spec.spl`: 4/4 PASS
- `test/01_unit/os/kernel/ipc/syscall_spm_cases_spec.spl`: 9/9 PASS
- `test/01_unit/os/kernel/loader/elf_loader_spec.spl`: 12/12 PASS
- `test/01_unit/os/kernel/loader/segment_mapper_spec.spl`: 14/14 PASS
- `test/01_unit/compiler/interpreter/text_char_code_at_codepoint_spec.spl`: 3/3 PASS
- `test/01_unit/runtime/string_char_code_at_utf8_cursor_spec.spl`: 2/2 PASS
- `test/01_unit/runtime/string_char_code_at_utf8_cursor_prevention_spec.spl`: 2/2 PASS
