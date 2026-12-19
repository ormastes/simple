# Seed 2bf12145c3f runs compiler-loading specs 20-44% slower in CPU

**Filed:** 2026-12-12 (seed redeploy for todo 1213, Fable go/no-go review)
**Status:** closed (2026-12-19)
**Area:** Rust seed (`src/compiler_rust`)

## Resolution (`CODE_SHA=c8dafa4a550261de2661bed125f711e059af8b7b`)

Resolved via HIR import memoization and `ModuleTable` function bloom filters across 12 `src/compiler_rust/compiler/src/` files (`hir/lower/{import_loader,lowerer}.rs`, `interpreter/mod.rs`, `interpreter_eval.rs`, `interpreter_module/{lazy_imports,module_loader,module_evaluator/evaluation_helpers}.rs`, `interpreter_state.rs`, `module_cache.rs`, `pipeline/module_loader.rs`, `value.rs`, `value_tests_glob_precedence.rs`).

Alternating-order A/B (`A/B/B/A/A/B`, `MemoryMax=8G`, `SIMPLE_EXECUTION_MODE=interpret`, same source tree on Linux `x86_64` with concurrent `rel100-rcverify-p3.service` running; `MemAvailable=34Gi`):
- **BASE** (`63717d4f4a7`): `/tmp/seedcpu_baseline_rel100_simple` (`sha256: 58c1ebf48eb58f4f1e71902ab8c2b537bf059a3b099668692615a824f8b8409c`)
- **OPT** (`c8dafa4a550`): `target-seedcpu/release/simple` (`sha256: 27885aeafae56940d49ece278813e1c5076601b603af2e98d0281ad452a23960`)

| spec | pairs | BASE mean (warm-only) | OPT mean | delta (warm-only) | RSS BASE -> OPT | verdict |
|---|---:|---|---|---|---|---|
| `hello_native.spl` `run` | 6 | 0.008 s user / 0.212 s wall | 0.010 s user / 0.348 s wall | +0.002 s (noise) | 29.7 -> 31.5 MB | rc=0 |
| `array_coverage_spec.spl` | 3 | 0.070 s user / 0.560 s wall | 0.067 s user / 0.087 s wall | -4.8% user | 41.2 -> 42.7 MB | rc=0 |
| `smf_cache_manager_cardinality_spec.spl` | 3 | 0.567 s user (0.470 s warm) | 0.423 s user | **-25.3% (-10.6% warm)** | 138.7 -> 139.0 MB | 2/2 OK |
| `compat_loader_local_reloc_target_spec.spl` | 3 | 29.130 s user (27.960 s warm) / 44.297 s wall | 19.700 s user / 23.897 s wall | **-32.4% (-29.5% warm), -46.1% wall** | 2,359.2 -> 2,354.5 MB (-0.2%) | 13/13 OK (BASE & OPT) |

The `-32.4%` (`-29.5%` warm-only) user CPU reduction on `compat_loader_local_reloc_target_spec.spl` cancels the original `+37–44%` regression (`1/1.44 = -30.6%`), with `-0.2%` RSS and identical pass counts.

### Cargo Verification (`CODE_SHA=c8dafa4a550`, `CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=2`)
- `simple-compiler --lib -- --test-threads=2`: **6,272 passed, 13 ignored, 2 failed**:
  - `scope_read_raw_handle_dispatch_preserves_order_utf8_and_wide_ids`: **PASS 1/1** solo (`--test-threads=1`, parallel global-state race).
  - `test_core_c_lane_simple_lsp_mcp_startup_initialize_reduced_source`: pre-existing size assertion (`1,226,240 >= 512,000` bytes; `b60a9a19a7a` wired parent watchdog into `simple_lsp_mcp` after `7cc3f81d8fd`, unrelated to Lane B).
- 15 targeted `simple-compiler` integration suites (`--test-threads=1`): **93 passed**, 5 pre-existing failures verified identical on `BASE` (`63717d4f4a7`) vs `OPT` (`c8dafa4a550`):
  - Pass (13 suites): `cfg_import_target_cache` (4/4), `import_probe_source_reads_once` (1/1), `import_reexport_hir` (3/3), `import_cycle_detection` (4/4), `group_import_binding_isolation` (4/4), `flatten_facade_reexport_owner_binding` (4/4), `flatten_single_symbol_reexport` (4/4), `interpreter_entry_import_binding` (2/2), `interpreter_imported_enum_static_overload` (3/3), `interpreter_imported_global_same_name_shadow` (3/3), `interpreter_imported_module_own_class_wins` (2/2), `same_name_class_owner_identity` (16/16), `same_name_fn_binding` (3/3).
  - Pre-existing (2 suites): `interpreter_flattened_module_globals` (35 passed, 4 pre-existing: `flattened_same_named_global_arrays_remain_owner_isolated` `1111` on BASE & OPT, `lambda_sees_global_written_after_capture` `10` on BASE & OPT, `real_vmm_sparse_init_preserves_active_root` visibility, `flattened_context_hooks_preserve_module_owner` `__exit__` `detail`), `interpreter_group_import_module_name_collision` (5 passed, 1 pre-existing: `path_derived_main_namespace_remains_suppressed` visibility identical on BASE & OPT).

---

## Original Report (2026-12-12)

The seed was redeployed to `bin/local/simple` on 2026-12-12 (sha256
`54d7f96f51a6733b...`, seed rev `2bf12145c3f`, built at release `f5f29276668`,
features `vulkan,cuda`). The previous seed is kept as `bin/local/simple.prev-20261212`
(sha256 `c51f041049ac5486...`, seed rev `02c60c366cd`).

Alternating-order A/B, 8G cap, same source tree:

| spec | old | new |
|---|---|---|
| hello `run` (6 pairs) | 0.02-0.04 s, 23.3 MB | 0.02-0.03 s, 23.6 MB |
| `array_coverage` (3 each) | 10.2-11.8 s wall | 10.6-11.3 s wall |
| `compat_loader_local_reloc_target` (2 each) | 15.35 s user, 2.33 GB | 21.0-22.1 s user, 2.46 GB |
| `smf_cache_manager_cardinality` (2 each) | 2.97 s user | 3.55-3.65 s user |

Light specs are unchanged; specs that load the compiler are 20-44% slower in CPU and
about 6% heavier. Pass counts and warning output are identical, so this is cost,
not behaviour. Likely also slows bootstrap stages that run on the seed (unmeasured).

Measurement trap: some old-seed runs report ~1.5 s user / ~282 MB against 20-26 s
wall (work not accounted to the timed process); discard those rows.

Next: bisect `02c60c366cd..2bf12145c3f` over `src/compiler_rust` + `src/runtime`.
Unverified first guesses: the 2026-12-12 struct-copy, array-evidence and float-box
ownership commits. Rollback if needed: move `bin/local/simple.prev-20261212` (and
the matching `.seed-rev`/`.seed-features` backups) back.
