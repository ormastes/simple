# Wave 3 Lane 1 — `verification_pending` Bug Closure & Verification Evidence (2026-12-22)

- **Base SHA (`origin/release/1.0.0`):** `9e86f3a1f377cf847b353e6b6d0589b11ddd8e01` (post-`#19625`)
- **Host:** Linux `aarch64` (`MemoryMax=4G -p MemorySwapMax=0` per `simple` invocation)
- **Stage 2 (`rc-1.0.0-rc.78` `linux-aarch64` `PHASE=1`):** `bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08` (supports `run`, SMF `compile`, and real ARM64 ELF native compile via `--format=native --backend=cranelift`; `--backend=llvm` unavailable in this `rc.78` build)
- **Local Rust seed (`/home/yoon/dev/simple/bin/simple`):** SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Summary

| Bug ID | Sev | Outcome | Key Evidence |
|---|---|---|---|
| `text_slice_omitted_end_native_contract_2026_10_12` | P1 | **closed** | Workaround at `src/app/test_runner/nogc_sync_mut/resource_policy.spl:18` already retired (`val significant = value[first_digit:]`); `cg_slice_expr` emits `INT64_MAX`, both `spl_str_slice` providers clamp; `rc.78` ARM64 native Cranelift ELF probe PASS (`omitted_mid=bcd`, `omitted_zero=abcd`, `omitted_end=`, `explicit_neg=bc`, `empty_omitted=`, `sig=12345`, rc `0`); `text_slice_omitted_end_codegen_spec.spl` 3/3 PASS; `text_slice_explicit_negative_and_bounds_prevention_spec.spl` 3/3 PASS. |
| `bare_enum_pattern_binding_in_compiler_2026_10_14` | P1 | **closed** | Workaround in `src/compiler/20.hir/hir_symbol_table_methods.spl:888` already retired (unqualified `case Function: true`); `rc.78` ARM64 native Cranelift ELF probe PASS (`other=false`, `fn=true`, `nil=false`, rc `0`); `bare_enum_pattern_field_subject_spec.spl` 1/1 PASS; new prevention spec `test/01_unit/compiler/hir/bare_enum_symbol_table_is_function_spec.spl` 3/3 PASS. |
| `adaptive_map_nil_payload_key_presence_2026-09-27` | P2 | held (`verification_pending`) | `adaptive_generic_collections_spec.spl` 10/10 PASS and `ordered_map_spec.spl` 10/10 PASS on interpreter; `rc.78` Cranelift native compile passed HIR/MIR/AOP weave (20 modules, 8 native) then hit `COMPILE_RC=137` under `MemoryMax=4G` during codegen (with warning `E-RT-HAL-014` on `adaptive_map::get` line 753). |
| `float_slot_assign_width_mismatch_2026-12-22` | P1 | held (`verification_pending`) | `float_slot_assign_width_spec.spl` 0/2 FAIL on older local seed `8fa24ec3`; `rc.78` Cranelift native compile of `float_slot_probe.spl` failed (`Compile error in backend (cranelift): Failed to compile function: main`). Added missing `Status: verification_pending` line to `.md` doc. |
| `file_explorer_preview_reads_vfs_by_path_2026-12-22` | P2 | held (`verification_pending`) | `finder_preview_read_spec.spl` 3/3 PASS on interpreter; `ormastes/simple-os` `apps/file_explorer/_FileExplorer/app.spl:123` still calls `self.vfs.read(full_path)` (forward-port + boot preview exercise pending). |
| `hir_semantic_pass_scope_dangling_hirtype_2026-11-24` | P1 | held (`verification_pending`) | `hir_pass_scope_skip_spec.spl` 4/4 PASS and `hir_semantic_pass_scope_safety_spec.spl` 3/3 PASS on Linux `aarch64` interpreter (previously timed out on Windows Stage-4); Phase 4 full-CLI bootstrap under `SIMPLE_HIR_SEMANTIC_PASS_SCOPE=1` still pending. |
| `enum_named_payload_default_dropped_2026_10_16` | P2 | held (`verification_pending`) | `enum_named_payload_owner_lowering_spec.spl` 2/2 PASS and `interpreter_enum_named_payload_spec.spl` 3/3 PASS; `rc.78 run` of `test/fixtures/compiler/enum_named_payload_defaults_flat_repro.spl` timed out at 60s (6/392 HIR modules). |

## Additional Hygiene Fixes (from `#19625` Review #21 & `#19623`)

- Quoted `bug_investigation_logs` entry `7` in `doc/08_tracking/bug/db/native_const_type_void_unit_tail_if_join_2026-11-13.sdn:17` and resealed.
- Restored prior `SIMPLE_BOOTSTRAP` value in `test/01_unit/app/cli/native_build_bootstrap_output_binary_spec.spl` (1/1 PASS).
- Added missing `Status:` headers to `float_slot_assign_width_mismatch_2026-12-22.md` (`verification_pending`), `seed_i32_extern_return_not_sign_extended_2026-12-22.md` (`open`), and `seed_jit_option_wrapper_per_call_not_released_2026-12-22.md` (`open`). `check-bug-status-consistency.shs`: `PASS — 3361 doc(s) checked, 0 disagreement(s)`.

## Exact Commands Run

- Interpreter specs: `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 /home/yoon/dev/simple/bin/simple test <spec> --mode=interpreter`
- `rc.78` native Cranelift probes: `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 120 $RC78 compile <probe.spl> --format=native --backend=cranelift -o <out> && <out>`
  - `text_slice_probe.spl`: `omitted_mid=bcd omitted_zero=abcd omitted_end= explicit_neg=bc empty_omitted= sig=12345`, `SLICE_RUN_RC=0` (9.07s)
  - `bare_enum_probe.spl`: `other=false fn=true nil=false`, `BARE_ENUM_RC=0` (0.54s)
  - `float_slot_probe.spl`: `Compile error in backend (cranelift): Failed to compile function: main` (`FLOAT_RUN_RC=127`)
  - `adaptive_map_probe3.spl`: HIR/MIR/AOP weave OK, `COMPILE_RC=137` under `MemoryMax=4G` during Cranelift codegen
