# Wave Q4 Open Bug Drain Evidence (2026-12-22)

- **Lane:** Q4 (`wave-f-worker`)
- **Base commit (`Q_BASE`):** `6cf648788ca05b658d01734fd5a251a34648fc90`
- **Branch:** `work/rel100-carbon-wave-q4-open-bug-drain-20261222`
- **Host:** `linux_aarch64` (NVIDIA GB10 GPU)
- **Bootstrap seed:** `<frozen-wave-q-base-seed>` (SHA-256 `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`)
- **Forbidden paths untouched:** `src/compiler_rust/`, `src/os/`, `src/lib/nogc_sync_mut/text_layout/font_types.spl`, `doc/08_tracking/todo/todo_db.sdn`. Zero Cargo commands executed.

## 1. `[P2] rc74_spk_runtime_missing_spl_cranelift_new_aot_module_config_v2_2026_12_12`

- **Disposition:** Kept `OPEN (P2)` (no `.md` file exists; `.sdn` updated).
- **Source check (`git grep spl_cranelift_new_aot_module_config_v2 -- src/ scripts/`):**
  - Implemented in Rust seed: `src/compiler_rust/compiler/src/codegen/cranelift_sffi.rs:2071` (registered in `runtime_sffi.rs:2174`, `elf_utils.rs:934`, `interpreter_extern/mod.rs:1130`).
  - Referenced in Simple: `src/lib/nogc_sync_mut/sffi/codegen.spl:22`, `src/compiler/70.backend/backend/stage4_symbol_closure.spl:374`.
  - Still an `rt_trap_unimplemented` stub for core-c-bootstrap builds without a Cranelift provider: `src/runtime/runtime_cranelift_bridge_stub.c:79`.
  - Packaging symbol gate: `scripts/check_release_payload.shs:419-430`.
- **Release check:** `gh release list --repo ormastes/simple --limit 15`, `gh api repos/ormastes/simple/releases`, and `git ls-remote --tags origin '*rc*'` all returned empty from this host — no newer published `linux-aarch64` bootstrap SPK superseding `rc.74` could be verified.
- **Contract script check (`sh test/01_unit/scripts/spk_bootstrap_runtime_symbols_test.shs`):**
  - Checks `(a)`–`(f)` PASS.
  - Check `(g3)` FAIL on `linux_aarch64`: `[FAIL] bootstrap runtime binary simple.exe missing required defined symbol(s) referenced by payload sources: spl_cranelift_new_aot_module_config_v2 rt_string_from_byte_array rt_process_exists` (expected `'no symbol table'`).
- **Shard hardening:** Added `bug_scope_selectors` (`seed`), `bug_acceptance` (`crit_spk_symbol_contract`, `crit_linux_aarch64_spk_published_and_verified`), `bug_acceptance_receipts` (`fail` for g3, `not_run` for published SPK), and `bug_blockers` (`blk_rc74_newer_spk_asset`, `blk_spk_sym_test_g3_linux_elf`).

## 2. `[P3] unit_spec_hangs_42_excluded_2026-08-27`

- **Disposition:** Kept `OPEN (P3)` (`18/40` remain: `12` frozen `src/os` specs in `ormastes/simple-os` + `6` non-frozen `>60s` AST-interpreter throughput specs).
- **Measurements on `<frozen-wave-q-base-seed>` (`systemd-run --user --scope -q -p MemoryMax=4G timeout 60 env SIMPLE_LIB=src ... test <spec> --mode=interpreter`):**

| Spec | Before | After | Notes |
|---|---|---|---|
| `test/01_unit/lib/common/text_layout/font_renderer_spec.spl` | `45/49 FAIL (46.05s, rc=1)` | **`49/49 PASS (46.86s, rc=0)`** | Fixed (see below) |
| `test/01_unit/lib/common/search/unicode_17_0_0_spec.spl` | `timeout (60.04s, rc=124)` | unchanged | 154 lines; exhaustive `0..=0x10FFFF` loop in AST interpreter |
| `test/01_unit/compiler/50.mir/hwir_zca_target_trap_exhaustive_oracle_spec.spl` | `timeout (60.04s, rc=124)` | unchanged | 146 lines; exhaustive HWIR oracle in AST interpreter |
| `test/01_unit/lib/common/web/browser_session_security_boundary_spec.spl` | `timeout (60.04s, rc=124)` | unchanged | 1,526 lines; multi-session JS suite |
| `test/01_unit/lib/common/web/browser_session_fetch_wasm_chain_spec.spl` | `timeout (60.04s, rc=124)` | unchanged | 6,878 lines; 250-example fetch/WASM/JS suite |
| `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl` | `timeout (60.04s, rc=124)` | unchanged | 785 lines; compositor render suite |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_renderer_spec.spl` | `timeout (60.03s, rc=124)` | unchanged | 2,780 lines; browser render suite |

- **Root-cause fixes for `font_renderer_spec.spl`:**
  1. `src/lib/nogc_sync_mut/text_layout/font_provider.spl`: moved duplicate `/usr/share/fonts/truetype/liberation/LiberationSerif-Regular.ttf` below the bundled serif faces in `browser_serif_font_candidates()` (matching `browser_sans_font_candidates()` and `browser_mono_font_candidates()`). On Linux, `browser_platform_serif_faces()` already places `LiberationSerif-Regular.ttf` at index 0.
  2. `test/01_unit/lib/common/text_layout/font_renderer_spec.spl`: updated `has_sffi_ttf()` source-contract assertion (`if val Some(rasterizer) = self.ttf_rasterizer:`), updated facade-lock source-contract assertions (`mutex_new_gate`/`mutex_unlock_gate`/`None`), and updated Arabic `"und"` assertion to match `_resolved_font_script_language` (Chrome-159 per-script fallback routes `"und"` Arabic runs to `Noto Sans Arabic`, returning `glyph_run.valid == true`).
  3. Caller spot-check: `test/01_unit/app/ui.chromium/text_metrics_spec.spl` ran (`8/14 PASS`, serif-order test passed; 6 unrelated pre-existing failures).

## 3. `[P2] seed_push_tail_and_byval_aliases_2026-12-13` (False-Close Audit)

- **Before edit:** `tracking close --dry-run --format=json` returned `allowed_common_global` (`allowed=true`, `rc=0`) — **FALSE-CLOSE HOLE** (`3022c4be1ec` stripped `bug_blockers` while `bug_acceptance` only held two file-read string-pin specs).
- **Local specs on `<frozen-wave-q-base-seed>`:**
  - `test/01_unit/compiler/backend/seed_push_tail_and_byval_aliases_reproducer_spec.spl`: `2/2 PASS` (`1.04s`, `rc=0`).
  - `test/01_unit/compiler/backend/seed_push_tail_and_byval_aliases_prevention_spec.spl`: `2/2 PASS` (`1.81s`, `rc=0`).
- **Plug applied:** Added `bug_scope_selectors` group `seed`, unmet criterion `crit_seed_nonmut_writeback_policy` (`route_ref=seed`, `policy=specific_env`), `not_run` receipt `rcpt_q4_seed_nonmut_policy_20261222`, and restored `bug_blockers` row `blk_seed_array_legacy_pin` covering Rust seed non-`mut` array writeback invariants (`stored_array_values.rs:168`, `function_exec.rs`).
- **Disposition:** Kept `OPEN (P2)`.

## 4. `[P3] formal_verification_2_0_execution_linkage_and_test_runtime` (False-Close Audit)

- **Before edit:** `tracking close --dry-run --format=json` returned `allowed_common_global` (`allowed=true`, `rc=0`) — **FALSE-CLOSE HOLE** (`3022c4be1ec` stripped `bug_blockers` while `bug_acceptance` only held 8 SPipe/assurance contract unit specs).
- **Local specs on `<frozen-wave-q-base-seed>`:**
  - `test/01_unit/compiler/assurance/formal_execution_linkage_boundary_spec.spl`: `simple test` -> `rc=1` (`zero-examples`, standalone `fn main()`); `simple run` -> `passed=37 failed=0` (`rc=0`).
  - `test/01_unit/compiler/assurance/formal_receipt_spec.spl`: `11/11 PASS` (`1.82s`, `rc=0`).
  - `test/01_unit/compiler/assurance/verified_release_gate_spec.spl`: `12/12 PASS` (`1.90s`, `rc=0`).
  - `test/01_unit/compiler/assurance/formal_delivery_gates_spec.spl`: `6/6 PASS` (`1.86s`, `rc=0`).
  - `test/01_unit/compiler/common/assurance/evidence_receipt_spec.spl`: `12/12 PASS` (`1.78s`, `rc=0`).
  - `test/01_unit/compiler/verification/formal_gate_collectors_spec.spl`: `9/9 PASS` (`4.16s`, `rc=0`).
  - `test/01_unit/compiler/assurance/proof_dag_spec.spl`: `13/13 PASS` (`1.74s`, `rc=0`).
  - `test/01_unit/compiler/verification/trust_audit_spec.spl`: `11/11 PASS` (`1.67s`, `rc=0`).
- **Host FV toolchain check:** `lean`, `lake`, `leanchecker`, `lean4export`, and `nanoda` all absent (`FV_TOOLS_ABSENT`).
- **Plug applied:** Added explicit `bug_scope_selectors` matching every non-empty `route_ref` (`interpreter-unit`, `fv2-gate4-5-lean`, `fv2-gate5-sail-rv32`), 2 unmet Gate 4–5 criteria (`fv2_gate4_5_lean_independent_replay`, `fv2_gate5_sail_rv32_add_equiv`) with `not_run` receipts, and restored both `bug_blockers` rows.
- **Disposition:** Kept `OPEN (P3)`.
