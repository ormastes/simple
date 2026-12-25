# Verification-pending rows, lane D, batch 4 (2026-12-24, linux_aarch64)

S2C, S2A, the seed and the commands `run`, `llvm` and `cranelift` are those of `vpclean_r2d_batch2_2026-12-24.md`. The commands for the
x86_32 kernels are in `vpclean_r2d_batch3_2026-12-24.md`. QEMU runs use `-kernel`: no firmware boot and no board. That gap is open in
simple-os as `baremetal_i686_no_real_firmware_boot_lane_2026-11-16`.

## Closed

`simpleos_x86_32_entry_and_syscall_symbols_not_exported_2026-12-23`: the boots of four entries, green and red, are in the batch 3 file.
The two others have their own rows: `wm_host_seam` in `llvm_32bit_target_i64_struct_field_one_word_2026-12-23`, `os_entry` in the new
`simpleos_x86_32_userlib_syscall_missing_2026-12-24`.

`selfhosted_interp_array_reverse_keeps_receiver_2026-12-23` and `selfhosted_interp_char_cast_to_int_refused_2026-12-23`: `run`, fixtures in
`vpclean_r2d/`. S2C has both repairs compiled in (its source `52511d7e419` contains them), S2A has neither.

| Fixture | S2C | S2A |
|---|---|---|
| `array_reverse.spl` | `[2, 1, 3]` / `[4, 3, 2, 1]` / `[1, 2, 3, 4] [4, 3, 2, 1]` | `[3, 1, 2]` / `[1, 2, 3, 4]` / `[1, 2, 3, 4] [4, 3, 2, 1]` |
| `char_cast.spl` | `97 98 233` | `cannot cast text to an integer` |

Specs on the seed at `5dacd9b8d59`: `interpreter_array_reverse_spec` 16 of 16, `interpreter_char_cast_spec` 7 of 7,
`selfhosted_vpclean_shapes_prevention_spec` 4 of 4.

`simpleos_x86_32_compiled_text_empty_2026-12-23`: the kernel `vpclean_r2d/x86_32_text/text_entry.spl`, built by S2C.

| Boot files | Serial output of `spl_start` |
|---|---|
| `bb201758005` | `[text] direct` / `[text] through a function` / `[text] chosen yes` / `[text] end` |
| `5dacd9b8d59`, only the pointer parameters of `rt_string_new` and `rt_string_new_literal` 8 bytes wide again | four empty lines |
| `7aea5901c5c~1` | does not link: `undefined symbol: rt_interp_cstr` |

Specs on the seed: `baremetal_32bit_call_width_contract_spec` 5 of 5 and `x86_32_boot_text_runtime_contract_spec` 1 of 1 at `5dacd9b8d59`; the first
fails 2 of 5 with the C files of `7aea5901c5c~1`. The four probe kernels print right with the old C files too: they write to the port and use no text.

## Held

- `native_bounds_check_dropped_after_call_shrinks_array_2026-12-23`. The seven other programs of `array_element_reads/` print their
  reads in range on S2C (LLVM and Cranelift) and then stop with `array index out of bounds`, exit code 1, which is right. S2C has neither
  repair, so they prove nothing: `native-build` leaves the pass off (`pass_status` in `src/compiler/60.mir_opt/mir_opt/mod.spl`).

  | Spec, seed | With the repair (`010930bdbcb`) | `bounds_check_elim.spl` of `c35e92886c0~1` (at `c4b42024e6e`) |
  |---|---|---|
  | `array_shrunk_native_reads_spec` | 8 of 8 | 2 of 8 |
  | `bounds_check_elim_spec` | 21 of 21 | 19 of 20 |
- `closure_generic_field_reads_erased_template_type_2026-12-23`. `closure_generic_field.spl`, LLVM: S2C prints `7 7 ab 2.5 3 -1`; S2A refuses
  it with `field 'size' on erased generic value 'T'`. Linux only; the row asks for Windows and BSD too.

## New

- `simpleos_x86_32_userlib_syscall_missing_2026-12-24` (P2). `native-build --target i686-unknown-none --entry-closure` of
  `examples/09_embedded/simple_os/arch/x86_32/os_entry.spl`, sources `ed2f4168749`, S2C, exit 1:

  ```
  src/os/userlib/syscall_raw.spl: unresolved name: syscall at src/os/userlib/syscall_raw.spl:102:14
  src/os/posix/signal_compat.spl: unresolved name: syscall at src/os/posix/signal_compat.spl:98:18 (undeclared import from `os.userlib.syscall_raw.syscall`)
  ```
- `seed_array_push_insert_keep_wide_value_2026-12-24` (P2): `seed_narrow_array_push.spl`, both modes of the seed; the output is in the row.
- `native_program_helper_lambda_generic_text_prints_address_2026-12-25` (P2). `generic_field_text_closure.spl`, linked runs, right is `ab-t`
  in the line `lambda plain joined`:

  | Lowered and linked by | Printed |
  |---|---|
  | S2C `native-build`, LLVM and Cranelift | `ab-t` |
  | `native_program_output`, seed, sources `52511d7e419` | `187650590864241t` |
  | `native_program_output`, seed, sources `c4b42024e6e` | `187650765484913t` |
- `simpleos_x86_32_text_join_compare_length_not_linked_2026-12-25` (P2). `vpclean_r2d/x86_32_text_join/text_join_entry.spl`, S2C, boot files of
  `bb201758005`: `undefined symbol: rt_strcat_tagged`, `rt_string_char_count`, `rt_text_eq_any`.
- `array_fill_differs_by_lane_2026-12-25` (P1). `vpclean_r2d/array_fill.spl`: seed interpreter `[0, 0, 0]`; S2C `run` `[1, 2, 3]`; S2C `native-build`
  `unresolved method call: fill`; seed JIT `Function 'Array.fill' not found`.
