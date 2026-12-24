# Verification-pending rows, lane D, batch 2 (2026-12-24, linux_aarch64)

- S2C: admitted Stage 2 of `52511d7e419559419088d4ec471f6642e2a3e2bc`, sha256 `e5941fe64de1`.
- S2A, the red control: admitted Stage 2 of `eefba6a212f834f738da33261ca7a7b9d0d8344f`, sha256 `12300caf1aed`.
- Seed for the specs: sha256 `c0c02d58fbd3`. Tested heads: `ca5a4ad4bfa` (the lane branch stood on this release merge, without
  commits of its own), except `interpreter_mut_param_copyout_spec`, at `1cde6f8e96b` (lane branch), its direct spec and the four specs of the u8 and inline-asm rows, at
  `c4b42024e6e` (lane branch).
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
| `native_generic_match_join_and_complement_2026-12-23` | `vpclean_r2d/generic_match_join.spl`, llvm and cranelift | `57 250 3 75 250 57 250 3 3` | llvm: `456 0`, then SIGSEGV |
| `native_generic_narrow_result_not_wrapped_2026-12-23` | `vpclean_r2d/generic_narrow_sum.spl`, llvm and cranelift | `44 44 -56 44 464 200 44` | llvm: `96 2400 64 2400 3712 200 96` |
| `imported_module_statements_silently_lost_2026-12-23` | `vpclean_r2d/imported_statement/main.spl`, run and llvm | `counter 1` / `main 1` | `main 0` on both |
| `selfhosted_run_u8_sum_not_wrapped_2026-12-23` | `rel100_c21f/selfhosted_narrow_sum_in_interpolation.spl`, run, llvm and cranelift | `4 4 4 4 44` | run: `260 260 260 260 300` |
| `inline_asm_new_always_x86_64_2026-12-23` | the two `inline_asm_helper_*` specs, run | 4 of 4, 4 of 4 | not run; see the red controls below |

Red control of each closed row:

- S2A, the same program and lane: `native_array_remove…`, `native_script_module_var…` (`fn:0,0`, then `fn:5,1`),
  `selfhost_interp_named_enum_payload…`, `native_generic_match_join…`, `native_generic_narrow_result…`,
  `imported_module_statements…`, `selfhosted_run_u8_sum…`.
- The spec without the source change of the repair, on the seed: `hir_bare_use…`.
- The spec before its repair, on the seed: `interp_copyout…`.
- The specs with the helper files before the repair, on the seed: `inline_asm_new…`.

The driver refuses the bare use before the lowering, on both compilers. The control is therefore
`hir_bare_use_missing_module_spec.spl` with the source change of `48e5360fe4c` taken out: 6 of 8; with it 8 of 8.

`interp_copyout_spec` with `SIMPLE_BIN=/nonexistent/simple`, seed. Before the repair (`6ff4cc775ff~1`): 62 of 62 fail,
61 only with `expected -1 to equal 0`. After it: 62 of 62 still fail, with `missing Simple binary for copy-out probe`
and the names of the variables to set. The row reports the unreadable text, not a fault of the compiler.

## `inline_asm.spl:369`

`SIMPLE_LIB=src <S2C> run test/01_unit/compiler/backend/inline_asm_helper_arch_spec.spl`, sources of release:

```
unresolved name: invalid at src/compiler/70.backend/inline_asm.spl:369:38
```

The same command with the raw text of `81fc3d056c1` on that line:

```
inline assembly helper target architectures
    it tags ARM helper blocks with TargetArch.ARM ... ok
    it tags RISC-V 64 helper blocks with TargetArch.RiscV64 ... ok
    it tags RISC-V 32 helper blocks with TargetArch.RiscV32 ... ok
    it keeps x86 helper blocks and InlineAsm.new default on TargetArch.X86_64 ... ok
SPEC FILE VERDICT: test/01_unit/compiler/backend/inline_asm_helper_arch_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0 in_development=0 blocked=0 dropped=0
Results: 4 total, 4 passed, 0 failed
```

## Held

| Row | Needs a Stage 2 with | Control on S2C |
|---|---|---|
| `enum_case_unknown_variant_matches_every_value_2026-12-23` | `789cfc3f631` | run of `vpclean_r2d/enum_case_unknown.spl` and llvm print `slow slow` |
| `native_bounds_check_dropped_after_call_shrinks_array_2026-12-23` | `e4279b4317f` | `shrunk_by_function.spl` is right already (llvm, cranelift), so it proves nothing; the other seven not run yet |
| `llvm_backend_specs_hidden_failures_2026-12-22` | the repair of `selfhosted_parser_refuses_tag_after_spec_name_2026-12-24` | parse error at `tag:` |

## New

- `native_unwrap_of_optional_generic_struct_forgets_type_2026-12-24` (P2): `opt().unwrap().item.size` with
  `opt() -> Box<Stat>?` is refused by the MIR lowering of release; `??`, `if val` and `Result` are accepted.
- `native_captured_record_field_reads_first_field_2026-12-24` (P1, lane R1) and
  `native_generic_field_text_default_prints_address_2026-12-24` (P1, lane O1), linked runs, all exit 0:

| Fixture in `vpclean_r2d/` | Expected | S2C llvm | S2C cranelift | release `4ad7e1b71c2`, lowered by the seed, llvm |
|---|---|---|---|---|
| `captured_record_field.spl` | `9` | `7` | `7` | `7` |
| `generic_field_text_default.spl` | `x` | `187651281509185` | `187651162995521` | `187650691599169` |

- `selfhosted_parser_refuses_tag_after_spec_name_2026-12-24` (P2).
- `selfhosted_interp_generic_narrow_result_keeps_wide_2026-12-24` (P2): S2C `run` of `generic_narrow_sum.spl` prints
  `44 300 -56 300 464 200 44`.
