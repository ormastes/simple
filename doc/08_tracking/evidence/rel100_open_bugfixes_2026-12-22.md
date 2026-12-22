# Open Bug Fixes & Verification Evidence on `release/1.0.0` (2026-12-22)

- **Authoring worktree base (`origin/release/1.0.0`):** `dd4ffcf96717cffbf5dda67ec1f0eadb504c1b7e`
- **Immutable Stage-4 lineage:** `dd6ad615d4f2a5d4490a451d4b5231d5be95be79` (`/home/yoon/dev/rel100-p3-verify`, `dirty=0`)
- **Binaries exercised:**
  - `p4/simple`: `/home/yoon/dev/rel100-p4-run/out/linux-x86_64-p4/simple` (`sha256:303df736aef71977924542e08e48a4c0e01e6ca0c33c5e9f45295528f3d66ab7`, `70M`, `PHASE=4`, `Simple v1.0.0-rc.1`)
  - `p4/essentials/simple_cli`: `/home/yoon/dev/rel100-p4-run/out/linux-x86_64-p4/essentials/simple_cli` (`sha256:34ed7da71c66bdcb4934b72203f8228423df1cb2bed6093c04440ca8d9e713b9`, `70M`, `Simple v1.0.0-rc.1`, `1,765` modules / `1,632` objects linked, `core-c-bootstrap` bundle)
  - Rust bootstrap seed (`route=interp` / `unit` specs): `src/compiler_rust/target/bootstrap/simple` (`sha256:d99f98ab558214aa45ff744ea7b945db997c91c5e7de6ebf788c93d21c133bab`)

## Summary Table

| Lane | Bug ID | Severity | Decision | Key Evidence |
|---|---|---|---|---|
| 1 | `safety_checker_case_some_never_matches_checks_skipped_2026-08-31` | P3 | **closed** | Stage-4 `p4/simple` native probe (`bare_hit=42 bare_miss=1 some_hit=42 some_miss=1`, `rc=0`); seed unit specs `18/18 PASS` + new `safety_checker_nullable_case_some_repro_spec.spl` `2/2 PASS`; `sffi_method_resolution_symbol` already returns `Some(...)`/`None`. |
| 2 | `stage4_full_cli_unlinkable_579_unresolved_runtime_symbols_2026-09-01` | P3 | **closed** | `p4/essentials/simple_cli` (`core-c-bootstrap` Stage-4 CLI): `check-no-unresolved-runtime-symbols.shs --bin` -> `PASS (0 unresolved)`, `nm -D --undefined-only` -> `0` `rt_`/`spl_`/`simple_` undefined; `stage4_full_cli_unresolved_runtime_repro_spec.spl` `4/4 PASS`, `unresolved_runtime_guard_fail_closed_prevention_spec.spl` `6/6 PASS`. |
| 4 | `seed_arm_debug_spy_acceptance_native_build_lane_2026-12-16` | P2 | **open** (fix landed) | Fixed `--threads=1` -> `--threads=2` at `test/03_system/compiler/arm_debug_spy_acceptance/debug_spy_binary_elf_spec.spl:92`. Both acceptance specs timed out (`rc=124`, 300s, `MemoryMax=8G`) on `linux_x86_64` fresh-worktree SCV cold-init + closure build. Remaining sub-item (c) blockers stay open. |
| 5 | `bootstrap_stage4_segfault_and_native_all_60s_file_timeout_2026-08-17` | P3 | **closed** | Defect 1 cleared (`p4/essentials/simple_cli` `load_sources` `2383/2383` complete, `1632/1632` linked, `0` SIGSEGVs, `--version` -> `Simple v1.0.0-rc.1`, `-c 'print 6 * 7'` -> `42`). Defect 2 fixed (`DEFAULT_NATIVE_FILE_TIMEOUT_SECS = 300` in `native_project/mod.rs:774,782`, pinned in `native_all/src/lib.rs:1355`). Defect 3 verified (`comparison_chain_then_paren_group_spec.spl` `6/6 PASS`, `parser_comparison_chain_not_generic_args_spec.spl` `6/6 PASS`, `compile data_ops.spl` `rc=0`). |

## Detailed Receipts

### Lane 1 — `safety_checker_case_some_never_matches_checks_skipped_2026-08-31`
- Stage-4 native probe compiled & executed in `/home/yoon/dev/rel100-p4-openfix-probe` (`dd6ad615d4f2a5d4490a451d4b5231d5be95be79`):
  - `SIMPLE_LIB=src SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap systemd-run --user --scope -q -p MemoryMax=8G timeout 300 p4/simple native-build --source build/openfix --entry build/openfix/safety_case_some_probe.spl --runtime-bundle core-c-bootstrap --threads 2 --low-memory --output build/openfix/safety_case_some_probe`
  - Result: `probe_compile_rc=0`, stdout `bare_hit=42 bare_miss=1 some_hit=42 some_miss=1`, `probe_run_rc=0`.
- `src/compiler/20.hir/sffi_identity.spl:33-40`: `sffi_method_resolution_symbol` already returns explicit `Some(method_id)` / `Some(func_id)` / `None`.
- Seed unit specs (`env -u SIMPLE_BINARY SIMPLE_LIB=src seed test --no-db ...`):
  - `test/01_unit/compiler/semantics/param_mutability_semantic_spec.spl`: `5 total, 5 passed, 0 failed` (`rc=0`)
  - `test/01_unit/compiler/semantics/iterator_invalidation_spec.spl`: `5 total, 5 passed, 0 failed` (`rc=0`)
  - `test/01_unit/compiler/semantics/transfer_share_semantic_spec.spl`: `8 total, 8 passed, 0 failed` (`rc=0`)
  - `test/01_unit/compiler/semantics/safety_checker_nullable_case_some_repro_spec.spl`: `2 total, 2 passed, 0 failed` (`rc=0`)
- No `src/compiler/**` edit required.

### Lane 2 — `stage4_full_cli_unlinkable_579_unresolved_runtime_symbols_2026-09-01`
- Artifact check against `p4/essentials/simple_cli` (`linux_x86_64`, `core-c-bootstrap` Stage-4 full CLI from `src/app/cli/main.spl`, `1,765` modules / `1,632` objects linked, `sha256:34ed7da71c66bdcb4934b72203f8228423df1cb2bed6093c04440ca8d9e713b9`):
  - `sh scripts/check/check-no-unresolved-runtime-symbols.shs --bin /home/yoon/dev/rel100-p4-run/out/linux-x86_64-p4/essentials/simple_cli` -> `binaries=checked(1 binary(ies))`, `archive=skipped`, `PASS — 0 symbol(s) checked across 1 binary(ies) + archive, 0 unresolved` (`rc=0`).
  - `nm -D --undefined-only /home/yoon/dev/rel100-p4-run/out/linux-x86_64-p4/essentials/simple_cli | grep -E ' (rt_|spl_|simple_)' | wc -l` -> `0`.
- Seed unit specs (`env -u SIMPLE_BINARY SIMPLE_LIB=src seed test --no-db ...`):
  - `test/01_unit/scripts/stage4_full_cli_unresolved_runtime_repro_spec.spl`: `4 total, 4 passed, 0 failed` (`rc=0`)
  - `test/01_unit/scripts/unresolved_runtime_guard_fail_closed_prevention_spec.spl`: `6 total, 6 passed, 0 failed` (`rc=0`)
- Honest scope note: `p4/essentials/simple_cli` links with the canonical `core-c-bootstrap` bundle (PR `#18615`); `stage4_full_cli_pure_runtime_provider_authority_missing_2026-12-14` separately tracks pure-runtime provider authority. Also note `simple_cli.log` recorded an optional `phase=smf_package state=failure` (`0/1765`) after the native executable itself linked (`1632/1632`) and published cleanly.

### Lane 4 — `seed_arm_debug_spy_acceptance_native_build_lane_2026-12-16`
- Fixed `test/03_system/compiler/arm_debug_spy_acceptance/debug_spy_binary_elf_spec.spl:92`: `--threads=1` -> `--threads=2` (Stage-3/4 worker pool rejects `--threads=1`).
- On `linux_x86_64` with `SIMPLE_QUALIFIED_RUNTIME=p4/simple` (`MemoryMax=8G`, `timeout 300`, `--no-db`):
  - `debug_spy_binary_elf_spec.spl` -> `elf_spec_rc=124` (timed out during fresh-worktree SCV cold-init + closure build).
  - `aop_acceptance_spec.spl` -> `aop_spec_rc=124` (timed out during fresh-worktree SCV cold-init + closure build).
- Stays `open` for remaining sub-item (c) blockers (Rust seed >30 GiB OOM on hello `--xray` closure, compiler binaries lacking `xray_*` ELF sections checked by `debug_spy_binary_elf_spec.spl` test 1, and `linux_aarch64` acceptance execution).

### Lane 5 — `bootstrap_stage4_segfault_and_native_all_60s_file_timeout_2026-08-17`
- **Defect 1 (Stage-4 `load_sources` SEGV on `src/app/cli/main.spl`):** Cleared by `p4/essentials/simple_cli` (`simple_cli.log`: `[build] phase=load_sources state=running unit_kind=files done=2383 total=2383 remaining=0 succeeded=2383 cached=0 failed=0`, `[mir-shard] link modules=1765 objects=1632 objectless=133`, `[build] phase=link state=succeeded`, `0` SIGSEGVs, `--version` -> `Simple v1.0.0-rc.1`, `-c 'print 6 * 7'` -> `42` from Batch 2 evidence).
- **Defect 2 (`native_all` 60s default timeout):** Fixed in `src/compiler_rust/compiler/src/pipeline/native_project/mod.rs:774,782` (`pub const DEFAULT_NATIVE_FILE_TIMEOUT_SECS: u64 = 300;`) and pinned in `src/compiler_rust/native_all/src/lib.rs:46,1355` (`fn native_build_provider_uses_compiler_sized_file_timeout()`).
- **Defect 3 (`data_ops.spl` comparison chain misparse):**
  - `test/01_unit/compiler/parser/comparison_chain_then_paren_group_spec.spl`: `6 total, 6 passed, 0 failed` (`rc=0`)
  - `test/01_unit/compiler/parser_comparison_chain_not_generic_args_spec.spl`: `6 total, 6 passed, 0 failed` (`rc=0`)
  - `env -u SIMPLE_BINARY SIMPLE_LIB=src seed compile src/app/office/sheets/data_ops.spl -o build/openfix/data_ops.smf`: `data_ops_compile_rc=0` (`135,397` bytes; note: `seed check src/app/office/sheets/data_ops.spl` stalled after `event=check_phase phase=file_start` past 180s and was cancelled).
- **Note on deferred Lane 3 (`simpleos_x86_64_font_atlas_park_8mib_per_owner_2026-12-22`):** Left untouched/`open` because in-place recycling of `kept[0].live` is unsafe under `#19237` (`FontRenderBatch` holds `atlas: FontAtlasPixels` by reference with no consumer refcount), and closing requires SimpleOS QEMU boot proof.
