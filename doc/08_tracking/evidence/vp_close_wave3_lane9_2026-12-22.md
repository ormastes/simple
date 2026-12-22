# Wave 3 Lane 9 — `verification_pending` Bug Closure & Verification Evidence (2026-12-22)

- **Base SHA (`origin/release/1.0.0`):** `80e95164a24bf574d799e8cdd92d9abd903b81d6` (post-`#19645`)
- **Host:** Linux `aarch64` (`MemoryMax=4G -p MemorySwapMax=0` per `simple` invocation)
- **Stage 2 (`rc-1.0.0-rc.78` `linux-aarch64` `PHASE=1`):** `bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08` (`compile <src> --format=native --backend=cranelift -o <out>`)
- **Local Rust seed (`bin/simple`):** SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Summary

| Bug ID | Sev | Outcome | Key Evidence |
|---|---|---|---|
| `native_matcher_float_to_equal_always_fails_2026-12-22` | P2 | **closed** | Landed fix `285b079602d` modified only `src/runtime/runtime_native.c` and spec (zero `src/compiler_rust/` changes). Verified both `test/01_unit/runtime/native_matcher_float_equality_spec.spl` (1/1 PASS) and new `test/01_unit/runtime/native_matcher_float_equality_prevention_spec.spl` (1/1 PASS; negative floats, `-0.0`/`0.0`, opposite-sign failure) via `native-build --backend cranelift` compiling fresh from worktree `src/runtime/runtime_native.c`. `direct-env-runtime-guard` PASS. Note: `rc.78` `float_spec_probe.spl` hit `COMPILE_RC=124` (85s, `unresolved method call: to_equal route=runtime-fallback`). |
| `selfhost_import_alias_lost_to_glob_bound_type_2026-12-22` | P2 | held (`verification_pending`) | `test/01_unit/compiler/20.hir/import_alias_same_named_class_spec.spl` 4/4 PASS on seed (`16.9s`). `rc.78` Cranelift 3-module probe (`use lib.core.*` + `use lib.shared.{Shared as Core}`) still reproduces the pre-fix bug (`COMPILE_RC=1`: `function 'open' accepts at most 1 argument(s), but 2 were provided`; `E_ATTR_REQUIRED_UNINIT: lib.core.Core.blocks`), confirming `rc.78` predates `supersede_glob_bound_alias`. |
| `leak_check_missing_canonical_provider_imports_2026_10_12` | P1 | held (`verification_pending`) | `rc.78` Cranelift compile of `test/01_unit/compiler/hir/leak_check_source_hir_spec.spl` timed out at 90s (`COMPILE_RC=124`; parsed 377/476 files under `MemoryMax=4G`). Retains `blk_leak_check_hir_timeout`. |
| `quic_h3_transport_tls_blocker_2026-08-20` | P3 | held (`verification_pending`) | `rc.78` Cranelift compile of `test/01_unit/lib/nogc_async_mut/quic/h3_server_loopback_spec.spl` timed out at 90s (`COMPILE_RC=124`; HIR 133/140 modules under `MemoryMax=4G`). Retains `crit_stage4_verify` pending. |
| `bootstrap_portability_k1_static_gate_drift_2026_10_12` | P2 | held (`verification_pending`) | `sh test/01_unit/scripts/bootstrap_k1_policy_selection_test.shs` PASS (`K1_RC=0`). `sh scripts/check/check-bootstrap-portability.shs </dev/null` FAIL (`PORT_RC=1`): `stage3_file_workers=0` phased-debug guard blocks test (`expected '0:config' got ''`). |
| `stage2_generic_tail_unwrap_reboxes_record_2026-11-19` | P1 | held (`verification_pending`) | Both `@workaround` markers remain active in `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:92` and `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:230` pending Stage-2/3 rebuild past `162c481782f`. |

## Exact Commands Run

- Seed Cranelift native-build specs (`SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 bin/simple test <spec> --mode=interpreter`):
  - `test/01_unit/runtime/native_matcher_float_equality_spec.spl`: 1/1 PASS (`RC=0`)
  - `test/01_unit/runtime/native_matcher_float_equality_prevention_spec.spl`: 1/1 PASS (`RC=0`)
  - `test/01_unit/compiler/20.hir/import_alias_same_named_class_spec.spl`: 4/4 PASS (`RC=0`, `16.9s`)
- `rc.78` Cranelift probes (`SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 $RC78 compile <src> --format=native --backend=cranelift -o <out>`):
  - `float_spec_probe.spl`: `COMPILE_RC=124` (85s, `unresolved method call: to_equal route=runtime-fallback`)
  - `alias_fix2/src/app/main.spl` (3-module `use lib.core.*` + `use lib.shared.{Shared as Core}`): `COMPILE_RC=1` (pre-fix repro: `function 'open' accepts at most 1 argument(s), but 2 were provided`; `E_ATTR_REQUIRED_UNINIT: lib.core.Core.blocks`)
  - `test/01_unit/compiler/hir/leak_check_source_hir_spec.spl`: `COMPILE_RC=124` (90s, parsed 377/476 files)
  - `test/01_unit/lib/nogc_async_mut/quic/h3_server_loopback_spec.spl`: `COMPILE_RC=124` (90s, HIR 133/140 modules)
- Shell gates & audits:
  - `sh test/01_unit/scripts/bootstrap_k1_policy_selection_test.shs`: `K1_RC=0` (PASS)
  - `timeout 60 sh scripts/check/check-bootstrap-portability.shs </dev/null`: `PORT_RC=1` (`FAIL stage3 config knobs: config value honoured: expected '0:config' got ''`)
  - `sh scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS`
  - `grep -rn "stage2_generic_tail_unwrap_reboxes_record_2026-11-19" src/`: 2 active `@workaround` markers (`core_codegen.spl:230`, `expr_dispatch.spl:92`)
