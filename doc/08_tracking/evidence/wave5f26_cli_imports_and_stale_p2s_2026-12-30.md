# Wave 5F-26 Evidence: CLI Entrypoint Builtin Imports and Stale Open P2 Sweep

Date: 2026-12-30
Base: `origin/release/1.0.0` (`42120d530e6e02971774c50b7274dd656eae115e`)
Branch: `work/fix-cli-imports-and-stale-p2s-wave5f26-20261229`
Host: `linux_x86_64`, `SIMPLE_FILE_WORKERS=1`, `MemoryMax=5G`, zero Cargo builds.

Binaries used:
- `SEED`: fresh Rust seed (`sha256=bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`, built from `5d0ac801eaa1850c2e4747d4bff4652f23d19d3f`, Cranelift backend, built without `--features llvm`)
- `S2`: genuine Stage-2 pure-Simple compiler (`sha256=a302cade03a41b4d38de11bb560657b0dcc32c20218b193dad566afdb5c65528`, `source_sha=22f83b6c195eea7b55869a98cc67b3d157056a66`, `stage2-provenance.receipt` `087179d9` `pure-simple`, `stage2-sanity.receipt` `e24c4693` `pass`, `Simple v1.0.2`)

## Task 1: Fix Stage-2 `compiler_cli_build` `[E-HIR-BUILTIN-IMPORT-001]` Blocker

Root cause: `src/compiler/20.hir/hir_lowering/_Expressions/expression_support.spl:85-91` forbids unimported calls to the 8 interpreter-only builtins (`env_get`, `env_set`, `type_of`, `file_exists`, `file_read`, `file_write`, `file_delete`, `file_is_regular_no_follow`) in compiled lanes (`Aot`/`Jit`/`SmfExec`).

Audit of all 17 `.spl` files in `src/app/compiler_entrypoint/` found two missing `file_exists` imports:
1. `src/app/compiler_entrypoint/inventory_win_stat_cache.spl` (line 197 called `file_exists(out_path)`): added `file_exists` to existing `use std.nogc_sync_mut.io.file_ops.{...}` import.
2. `src/app/compiler_entrypoint/inventory_cold_checkpoint.spl` (line 106 called `file_exists(out_path)`): added `file_exists` to existing `use std.nogc_sync_mut.io.file_ops.{...}` import.
3. `src/app/compiler_entrypoint/inventory_root_cache.spl`: already imported `file_exists` from `std.nogc_sync_mut.io.file_ops` at line 22; zero other unimported interpreter-only builtins remain in `src/app/compiler_entrypoint/`.

Verification:
- Static scan over all 17 files in `src/app/compiler_entrypoint/` for all 8 `is_interp_only_builtin_fn` symbols: `0 hits`.
- `S2 check --no-progress src/app/compiler_entrypoint/inventory_win_stat_cache.spl`: `OK` (`Semantic check passed with complete syntax and semantic coverage (1 file(s))`).
- `SEED test` (`--mode=interpreter --assert-ran --no-session-daemon --sequential --no-db --no-cache`):
  - `test/01_unit/app/compiler_entrypoint/inventory_win_stat_cache_spec.spl`: `6/6 PASS`
  - `test/01_unit/app/compiler_entrypoint/inventory_cold_checkpoint_spec.spl`: `6/6 PASS`
  - `test/01_unit/app/compiler_entrypoint/inventory_root_cache_spec.spl`: `4/4 PASS`
  - `test/01_unit/app/compiler_entrypoint/inventory_cold_checkpoint_refresh_spec.spl`: `3/3 PASS`
  - `test/02_integration/app/compiler_inventory_win_stat_cache_integration_spec.spl`: `1/1 PASS`
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: `version_bump_required: 0` (`PASS`, 16 packs up-to-date).

## Task 2: Stale Already-Fixed Open P2 Sweep

| Bug ID | Old Status | New Status | Evidence and Verdict |
|---|---|---|---|
| `seed_inject_call_without_arguments_refused_2026-12-25` | `open` | `closed` | Exact duplicate of already-closed `seed_inject_call_refused_before_injection_2026-12-25` (fixed by `2fcf927a2e`, present in `SEED`). Live strict JIT on `SEED`: `seed_inject_call_arity_repro_spec.spl` 2/2 PASS, `seed_inject_call_arity_prevention_spec.spl` 2/2 PASS. |
| `draw_ir_producer_allocation_counter_selfhost_gap_2026-07-31` | `open` | `closed` | Fix in `interpreter_run_abi.spl` is present in `S2` (`22f83b6c19`). Live on `S2`: `S2 run test/fixtures/native_heap_counters/array_growth.spl` printed `alloc=true capacity=true len=64` (`rc=0`); `S2 native-build --backend llvm --threads 1 --entry-closure` of `array_growth.spl` (`alloc=true capacity=true len=64`, `rc=0`) and `counter_scale.spl` (`idle allocs=0 bytes=0`, `arrays=true`, `bytes=true`, `used 100 10000`, `rc=0`); `native_heap_counters_growth_native_spec.spl` 1/1 PASS and `native_heap_counters_scale_native_spec.spl` 1/1 PASS with `SIMPLE_NATIVE_COMPILER=S2`; `interpreter_heap_counter_abi_spec.spl` 2/2 PASS. AC-6 / `WidgetDrawIrStorage` remains tracked in `FR-UI-RETAINED-WIDGET-DRAW-IR-0001`. |
| `seed_jit_tested_binding_appended_into_optional_array_stops_2026-12-24` | `open` | `closed` | Fixes `c6263da3ad` and `8229e97faa` are present in `SEED`. Live strict JIT on `SEED`: `jit_tested_binding_appended_into_optional_array_stops.spl` printed `ok true 2 true` (`rc=0`); new specs `test/01_unit/bugs/seed_jit_tested_binding_optional_array_repro_spec.spl` 2/2 PASS and `test/01_unit/bugs/seed_jit_tested_binding_optional_array_prevention_spec.spl` 2/2 PASS. |
| `seed_llvm_optional_expect_not_resolved_2026-12-24` | `open` | `verification_pending` | Source fix `b5564b5891` + `5eacd66215` present on `origin/release/1.0.0` (`mir/lower/lowering_expr_method.rs`). On `SEED`, fixture prints `0.5` in JIT (`rc=0`) and Cranelift native (`rc=0`), but `--backend=llvm` fails because `SEED` was built without `--features llvm` (`native backend 'llvm' is not available in this build`). Formal blocker `blk_need_llvm_seed_verify` recorded. |
| `seed_native_expect_on_array_pop_undefined_rt_expect_or_trap_2026-12-24` | `open` | `verification_pending` | Source fixes `b5564b5891` + `5eacd66215` (`hir/lower/expr/mod.rs:5059`) present on `origin/release/1.0.0`. On `SEED` (`5d0ac801ea`, predating `5eacd66215`) with `--native --backend=cranelift --runtime-bundle=core-c-bootstrap`: `native_expect_on_array_pop.spl` prints `expect 3` (`rc=0`), `empty_accessor/tested.spl` passes (`rc=0`), empty `pop().expect` panics with caller message (`rc=1`), `Color?.expect` and `Result<Color,text>.expect` pass (`rc=0`), but `[Color].first().expect` and `[Pair].last().expect` (from investigation log 1) still fail with `codegen: undefined symbol: rt_expect_or_trap`. Formal blocker `blk_need_post_5eacd66215_seed` recorded awaiting a rebuilt Rust seed. |

## Repository Gates

- Canonical `src/app/tracking/main.spl -- close bug <id> --db <shard> --dry-run`:
  - `seed_inject_call_without_arguments_refused_2026-12-25`: `verdict: allowed_route_complete` (`dry_rc=0`)
  - `draw_ir_producer_allocation_counter_selfhost_gap_2026-07-31`: `verdict: allowed_route_complete` (`dry_rc=0`)
  - `seed_jit_tested_binding_appended_into_optional_array_stops_2026-12-24`: `verdict: allowed_route_complete` (`dry_rc=0`)
  - `seed_llvm_optional_expect_not_resolved_2026-12-24`: `verdict: refused_missing_evidence` (`dry_rc=1`, held `verification_pending`)
  - `seed_native_expect_on_array_pop_undefined_rt_expect_or_trap_2026-12-24`: `verdict: refused_missing_evidence` (`dry_rc=1`, held `verification_pending`)
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: `version_bump_required: 0` (`PASS — 16 pack(s) verified, 0 cycles, versions valid`)
- `sh scripts/check/check-nil-outside-unsafe-added.shs --changed origin/release/1.0.0..HEAD`: `PASS — 2 file(s) checked, 0 nil added outside unsafe`
- `sh scripts/check/check-sdn-crc32-sealed.shs --range origin/release/1.0.0..HEAD`: `PASS — 4672 sealed .sdn file(s) checked at HEAD, 0 stale` (strictly 1 `.csm` per `.sdn`)
- `sh scripts/check/check-sdn-row-shape.shs` (5 modified shards): `PASS — 10 row(s) checked, 0 malformed`
- `sh scripts/check/check-spec-vacuity.shs` (2 new specs): `PASS -- 2 spec(s) checked, 0 new vacuous finding(s), 0 returned skip texts`
- `sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD`: `PASS — 3 transition(s) checked in origin/release/1.0.0..HEAD, every close carries existing reproducer + prevention specs`
- Zero at-sign check across commit message, evidence doc, and added `.sdn` lines: `PASS`
