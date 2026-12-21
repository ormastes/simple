# "cranelift: function address missing declaration" is a recovered probe miss

Status: CLOSED (P3)

## 2026-12-21 Verification (`wave-i3-p3-seed-parser-web`)

- **Base:** `ec3a81ca2d421df1d3d027f71ec4217c8ce04626` (`linux_aarch64`, `<tip-seed>` SHA-256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`).
- **Fix confirmed:** `src/compiler_rust/compiler/src/codegen/cranelift_sffi.rs:1717-1721` gates the message in `report_function_addr_probe_miss` behind `SIMPLE_CRANELIFT_SFFI_DEBUG`.
- **Live probe (strict JIT, real JIT + AOT handles):** `jit: mod=1 sig=2 ctx=3 blk=1 addr=0 end=3`, `aot: mod=4 sig=5 ctx=6 blk=1 addr=0 end=6` -> `0` missing-decl stderr lines by default; `2` lines with `SIMPLE_CRANELIFT_SFFI_DEBUG=1` (`rc=0`).
- **CU-015 specs:** `test/01_unit/compiler/backend/cranelift_function_addr_probe_miss_spec.spl` 1/1 PASS (`rc=0`); `test/01_unit/compiler/backend/cranelift_aot_module_codegen_error_spec.spl` 11/11 PASS (`rc=0`).
- **Evidence:** [wave_i3_p3_seed_parser_web_2026-12-21.md](../evidence/wave_i3_p3_seed_parser_web_2026-12-21.md).

## Observation

Bootstrap run 13 Stage 2 `compiler_cli_build.log` prints
`cranelift: function address missing declaration <fn>` for
`char_to_ascii` (x4), `cuda_device_count`, `cuda_sync`, `vulkan_device_count`,
`sleep_secs`, `file_read_bytes_result`, `elf_exec_plan`.

## Analysis

The line is an `eprintln!` in the seed runtime
(`src/compiler_rust/compiler/src/codegen/cranelift_sffi.rs:1578/1588`,
`rt_cranelift_function_addr_in_func`) fired on the FIRST lookup of a function
value that names a function defined in another module. The Simple caller
(`src/compiler/70.backend/backend/cranelift_codegen_adapter.spl`
`cl_translate_const_value`, `FuncPtr` arm) then declares the import from the
FuncPtr signature (`CL_LINKAGE_IMPORT`) and retries; only a second miss panics
with `Cranelift function address missing declaration: <fn>`.

The panic string occurs 0 times in the run-13 log and none of the 9 failed units
fail for this reason (all 9 are `Failed to declare module statics`, see
`export_list_static_visibility_not_lifted_2026-11-06.md`). Every address was
declared and emitted.

## Remaining work

The stderr line is misleading: it reads as an error during triage. Make the
first probe silent (a probe-only SFFI entry, or demote the message to a debug
env flag) in the seed runtime when the seed is next rebuilt.
