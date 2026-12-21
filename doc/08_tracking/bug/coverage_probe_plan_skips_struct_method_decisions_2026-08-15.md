# Coverage probe plan attributes 0 lines/decisions to executed struct methods
## Open 2026-09-16 — needs owner triage
## Triage 2026-11-25 — still OPEN, Rust-seed-only, out of bounded-fix scope

2026-11-25 triage (work/p3-baq-20261125): re-confirmed the 2026-09-13 triage.
The coverage probe plan / runtime store attribution lives only in the Rust
seed (`src/compiler_rust/compiler/src/mir/lower/lowering_coverage.rs`); a
repo-wide search finds no probe-plan attribution code in pure-Simple
`src/compiler`/`src/lib`/`src/app`. A fix therefore requires a Rust seed
change plus a cargo build, which this lane is forbidden to run, and the repro
additionally needs a `--coverage` run against a real Vulkan struct-method
spec. Left OPEN; no doc content changed beyond this note.

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Triage 2026-09-13
OPEN, out of scope for this lane: this shard's file column names
`src/compiler_rust/compiler/src/mir/lower/lowering_coverage.rs` — Rust seed
MIR coverage-lowering, not pure-Simple `src/lib`/`src/app`/`src/compiler`
source. The repro also requires a `--coverage` run plus a real Vulkan
struct-method spec to confirm against, which is not a cheap, isolated repro
within this pass's budget either way. Left OPEN, no doc content changed
beyond this line.

**Date:** 2026-08-15
**Status:** CLOSED (P3)
**Historical status (2026-12-08):** wait-verify (`mir::lower::tests::coverage_tests` 10/10 PASS on ARM64 Linux; deployed binary rebuild pending)
**Severity:** P3 — coverage measurement blind spot, not a runtime defect

## Symptom

`src/lib/nogc_sync_mut/gpu/engine2d/vulkan_presenter.spl` struct methods
(`VulkanEngine2dPresenterReceipt.is_valid`,
`VulkanEngine2dPresentDamageReceipt.is_direct_partial_present`) demonstrably
execute under `bin/simple test --coverage` (11 assertions on their results
pass in
test/01_unit/os/compositor/vulkan_present_damage_gate_branch_coverage_spec.spl),
yet the coverage report attributes **0/91 lines and 0/0 decisions** to the
module — any `@cover` threshold on it fails vacuously.

## Impact

Modules whose logic lives in struct methods (as opposed to free functions or
class methods) cannot be coverage-gated; per-layer coverage campaigns must
skip them, understating real coverage.

## Unblock

Extend the probe plan/runtime store attribution to struct-method bodies, or
document the scope limit in the coverage guide. Cross-check whether class
methods and free functions in the same file attribute correctly (they do in
sibling modules, e.g. vulkan_present_damage_gate.spl 9/9).

## Fix Implemented (2026-11-29, p3-sweep2o)

- Confirmed at tip that interpreter static site walking (`coverage_sites.rs:118` `Node::Struct` / `Node::Impl`) and `MirLowerer` (`test_struct_method_decision_probes`) already emit/record struct-method decisions in interpreter mode (`SIMPLE_EXECUTION_MODE=interpret SIMPLE_COVERAGE=1`: 3/3 decisions, 4 conditions, 10/10 lines across `check_free`, `Receipt.is_valid`, and `impl Receipt: is_large`).
- Found and fixed the live Rust-seed JIT gap: `run_file_jit_inner` and `run_source_in_memory_native` in `src/compiler_rust/driver/src/exec_core.rs` called `lower_to_mir_jit`, which hardcoded `coverage_enabled = false` and `current_file = None`, causing `SIMPLE_COVERAGE=1 simple.exe run ...` on the default JIT lane to write `total_decisions: 0`.
- Added `lower_to_mir_jit_with_coverage` in `src/compiler_rust/compiler/src/mir/lower/mod.rs`, wired `is_coverage_enabled()` + file path in `src/compiler_rust/driver/src/exec_core.rs`, and added `test_jit_struct_body_and_impl_method_coverage_probes_with_file` in `src/compiler_rust/compiler/src/mir/lower/tests/coverage_tests.rs`.
- Rebuilt `C:/dev/lanes/p3-wb-target/release/simple.exe` and verified `SIMPLE_JIT_STRICT=1 SIMPLE_COVERAGE=1`: `total_decisions: 5, covered_decisions: 5` (covering free fn line 2, struct-body method `Receipt.is_valid` line 11, and impl method `Receipt.is_large` line 17) and `total_conditions: 4, covered_conditions: 2`. Note: `bin/simple.exe` / stage-2 self-hosted binaries still need rebuild (`fix-implemented-verification-pending`), and `vulkan_presenter.spl` has been removed from `src/lib/nogc_sync_mut/gpu/engine2d/`.


## Addendum 2026-12-06 (lane p3-k2) — still blocked (on redeploy, not on the fix)

Re-verified at `origin/release/1.0.0` (`c8f2ea06adc`): the 2026-11-29 seed fix
is at tip (commit `83e556790bf`) — `lower_to_mir_jit_with_coverage`
(`src/compiler_rust/compiler/src/mir/lower/mod.rs`) is wired into
`driver/src/exec_core.rs`, and `mir/lower/lowering_coverage.rs` still owns
probe attribution. What remains blocked is deployment, not code: the deployed
`bin/simple.exe` and the stage-2 self-hosted binaries predate the fix
(`fix-implemented-verification-pending`). Next action: redeploy the seed /
rebuild stage-2, then re-run a `--coverage` struct-method spec — the original
`vulkan_presenter.spl` repro module has been removed from
`src/lib/nogc_sync_mut/gpu/engine2d/`, so pick a current struct-method module —
and close.

## Closed 2026-12-21 (Wave K2, `wave-k2-p2-compiler-rt-vp`)

- Status: CLOSED (P3) (`fixed`, `allowed_route_complete`, `source_sha=e0fc1e0f0bf3e682c5aaa7bb2c4356aa49a77f7c`, `<tip-seed>` sha256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`).
- Source wiring confirmed at `src/compiler_rust/driver/src/exec_core.rs:819,854-856,1217,1632-1634` (`lower_to_mir_jit_with_coverage`).
- Live `SIMPLE_COVERAGE=1` verification on `<tip-seed>` with free fn `check_free` (line 2), struct-body method `Receipt.is_valid` (line 11), and `impl Receipt: is_large` (line 17):
  - Strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`): `RC=0`, `total_decisions: 11, covered_decisions: 4, total_conditions: 14, covered_conditions: 2` (lines 2, 11, 17 all hit both true and false branches; line 11 conditions hit both outcomes). Honest note: `lines` / `functions` summary tables remain `0/0` under JIT (decision/condition instrumentation only).
  - Interpreter (`--mode=interpreter`): `RC=0`, `total_lines: 11/11, total_functions: 4/4, total_decisions: 4/3, total_conditions: 9/2`.
- CU-015 `_spec.spl` pair:
  - `test/01_unit/compiler/mir/coverage_struct_method_decisions_repro_spec.spl`: 2/2 PASS (`RC=0`, `outcome=OK`)
  - `test/01_unit/compiler/mir/coverage_struct_method_decisions_prevention_spec.spl`: 2/2 PASS (`RC=0`, `outcome=OK`)
- Prior Rust unit test receipt preserved (`mir::lower::tests::coverage_tests` 12/12 PASS, 2026-12-10 W8-8). Evidence: `doc/08_tracking/evidence/wave_k2_p2_compiler_rt_vp_2026-12-21.md`.
