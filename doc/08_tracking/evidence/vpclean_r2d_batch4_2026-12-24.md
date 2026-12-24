# Verification-pending rows, lane D, batch 4 (2026-12-24, linux_aarch64)

S2C, S2A, the seed and the commands `run`, `llvm` and `cranelift` are those of `vpclean_r2d_batch2_2026-12-24.md`. The commands for the
x86_32 kernels are in `vpclean_r2d_batch3_2026-12-24.md`. QEMU runs use `-kernel`: no firmware boot and no board. That gap is open in
simple-os as `baremetal_i686_no_real_firmware_boot_lane_2026-11-16`.

## Closed

`simpleos_x86_32_entry_and_syscall_symbols_not_exported_2026-12-23`: the boots of four entries, green and red, are in the batch 3 file.
The two others have their own rows: `wm_host_seam` in `llvm_32bit_target_i64_struct_field_one_word_2026-12-23`, `os_entry` in the new
`simpleos_x86_32_userlib_syscall_missing_2026-12-24`.

## New

- `simpleos_x86_32_userlib_syscall_missing_2026-12-24` (P2). `native-build --target i686-unknown-none --entry-closure` of
  `examples/09_embedded/simple_os/arch/x86_32/os_entry.spl`, sources `ed2f4168749`, S2C, exit 1:

  ```
  src/os/userlib/syscall_raw.spl: unresolved name: syscall at src/os/userlib/syscall_raw.spl:102:14
  src/os/posix/signal_compat.spl: unresolved name: syscall at src/os/posix/signal_compat.spl:98:18 (undeclared import from `os.userlib.syscall_raw.syscall`)
  ```
- `seed_array_push_insert_keep_wide_value_2026-12-24` (P2): `seed_narrow_array_push.spl`, both modes of the seed; the output is in the row.
