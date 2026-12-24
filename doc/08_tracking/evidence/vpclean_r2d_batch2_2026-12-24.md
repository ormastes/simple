# Verification-pending rows, lane D, batch 2 (2026-12-24, linux_aarch64)

- S2C: admitted Stage 2 of `52511d7e419559419088d4ec471f6642e2a3e2bc`, sha256 `e5941fe64de1`.
- S2A, the red control: admitted Stage 2 of `eefba6a212f834f738da33261ca7a7b9d0d8344f`, sha256 `12300caf1aed`.
- Seed for the specs: sha256 `c0c02d58fbd3`, sources of release `ca5a4ad4bfaf`.
- `run`: `SIMPLE_LIB=src <stage2> run <program>`. `llvm`: `native-build --backend llvm --entry <program> --entry-closure`.
  `cranelift`: `native-build --backend cranelift --runtime-bundle core-c-bootstrap --entry <program> --entry-closure`.

## Closed

| Row | Program, lane | S2C | S2A |
|---|---|---|---|
| `native_array_remove_returns_tagged_word_2026-12-23` | `rel100_p3p4_sdk/native_array_remove_result.spl`, llvm | `i64 200 201` / `text a` / `f64 1.5` / `u8 200` | 1600 1601, addresses, 1600 |
| `native_script_module_var_two_copies_2026-12-23` | `vpclean_r2d/script_module_var.spl`, llvm | `top=1,1 fn:1,1` / `after bump top=6,2 fn:6,2` | `top=1,1 fn:0,0` / `after bump top=1,1 fn:5,1` |
| `selfhost_interp_named_enum_payload_unresolved_method_2026-12-23` | `compiler/enum_named_payload_reordered.spl`, run | `w=2 h=9` / `name=ok code=5` / `eval h` / `eval w` / `w=3 h=4` | unresolved method call: Rect |
| `hir_bare_use_of_missing_module_item_silent_2026-12-23` | `vpclean_r2d/bare_use_missing_module.spl`, run | unresolved import | unresolved import: no red control; see below |
| `interp_copyout_spec_fails_all_without_simple_bin_2026-12-24` | the spec with `SIMPLE_BIN` | 62 of 62 | not run; the fault was in the test, see below |

The driver refuses the bare use before the lowering, on both compilers. The control is therefore
`hir_bare_use_missing_module_spec.spl` with the source change of `48e5360fe4c` taken out: 6 of 8; with it 8 of 8.

`interp_copyout_spec` with `SIMPLE_BIN=/nonexistent/simple`, seed. Before the repair (`6ff4cc775ff~1`): 62 of 62 fail,
61 only with `expected -1 to equal 0`. After it: 62 of 62 still fail, with `missing Simple binary for copy-out probe`
and the names of the variables to set. The row reports the unreadable text, not a fault of the compiler.

## Held

| Row | Needs a Stage 2 with | Control on S2C |
|---|---|---|
| `enum_case_unknown_variant_matches_every_value_2026-12-23` | `789cfc3f631` | run of `vpclean_r2d/enum_case_unknown.spl` prints `slow slow` |
| `native_bounds_check_dropped_after_call_shrinks_array_2026-12-23` | `e4279b4317f` | not run yet |
| `llvm_backend_specs_hidden_failures_2026-12-22` | the repair of `selfhosted_parser_refuses_tag_after_spec_name_2026-12-24` | parse error at `tag:` |
