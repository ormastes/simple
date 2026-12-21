# Wave K Lane K2 — P1/P2/P3 Compiler & Runtime VP Verification (2026-12-21)

- **Session ID:** `wave-k2-p2-compiler-rt-vp`
- **Branch:** `work/rel100-carbon-wave-k2-p2-compiler-rt-vp-20261221`
- **Base commit (`source_sha`):** `e0fc1e0f0bf3e682c5aaa7bb2c4356aa49a77f7c`
- **Frozen seed binary (`<tip-seed>`):** Rust bootstrap seed snapshot
- **Artifact digest (`artifact_digest`):** `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`
- **Host / environment_id:** `linux_aarch64` (NVIDIA GB10)
- **Cargo runs / Rust edits:** 0 (zero-cargo lane)

## Summary Dispositions

| # | Bug ID | Severity | Disposition | Key Evidence |
|---|--------|----------|-------------|--------------|
| 1 | `check_token_text_interner_survives_file_scope_teardown_2026-11-07` | P1 | HOLD `verification_pending` | Authored probe `test/native_check_token_interner_teardown/main.spl` fails in both interpreter (`RC=1`, `E1002: _mutex_handle_or_abort`) and strict JIT (`RC=21`, `[engine-demotion]`, `E-REPO-HYGIENE`, `semantic_complete=false`); admitted pure-Simple native runner execution pending. |
| 2 | `native_test_wrapper_filename_name_max_2026_11_08` | P2 | HOLD `verification_pending` | All 19/19 authored helper/artifact/owner scenarios PASS on `<tip-seed>`; long-path pos (1/1 `RC=0`) and neg (0/1 `RC=1`) run on interpreter, but `--mode=native` degrades (`mcdc-unavailable:compiler-lacks-probe-emission`, `MC/DC: NOT COMPLIANT`). Admitted pure-Simple native runner with enabled MC/DC pending. |
| 3 | `os_crypto_jit_unresolved_symbol_rootcause_2026-07-30` | P2 | HOLD `verification_pending` | `cipher_check_spec.spl` 1/1, `blake3_kat_spec.spl` 6/6, `hotp_totp_kat_spec.spl` 23/23 PASS (interpreter); strict JIT probe `os.crypto.blake3.{blake3}` exits 0 (`blake3_len=32`, zero unresolved symbol). Pure-Simple self-hosted binary verification remains pending per 2026-12-08/2026-12-19 gates. |
| 4 | `coverage_probe_plan_skips_struct_method_decisions_2026-08-15` | P3 | **CLOSED (`fixed`)** | Live `SIMPLE_COVERAGE=1` probes PASS on strict JIT (`total_decisions: 11, covered_decisions: 4, total_conditions: 14, covered_conditions: 2`) and interpreter (`total_lines: 11/11, total_functions: 4/4, total_decisions: 4/3, total_conditions: 9/2`). CU-015 pair `coverage_struct_method_decisions_repro_spec.spl` (2/2 PASS) and `coverage_struct_method_decisions_prevention_spec.spl` (2/2 PASS). |

## Per-Bug Verification Logs

### 1. `check_token_text_interner_survives_file_scope_teardown_2026-11-07` (P1 — HOLD)

- Source confirmation: `src/app/check/main.spl:238` calls `core_token_text_intern_reset()` after `lexer_release_parse_source_globals()`.
- Existing frontend unit specs (`SIMPLE_LIB=src <tip-seed> test --mode=interpreter`):
  - `test/01_unit/compiler/frontend/token_intern_owner_lifetime_spec.spl`: `6 total, 6 passed, 0 failed` (`RC=0`)
  - `test/01_unit/compiler/frontend/parse_scratch_scope_owner_spec.spl`: `5 total, 5 passed, 0 failed` (`RC=0`)
  - `test/01_unit/compiler/frontend/persistent_parse_owner_contract_spec.spl`: `5 total, 3 passed, 2 failed` (`RC=1`, pre-existing failures; untouched)
- Authored production probe (`test/native_check_token_interner_teardown/main.spl` with `test/native_check_token_interner_teardown/fixture.spl`):
  - Interpreter (`--mode=interpreter`): `RC=1`, `error[E1002]: function '_mutex_handle_or_abort' not found`
  - Strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`): `RC=21`, emitted `[engine-demotion] reason=hybrid-interp-splice`, and `run_check(["--json", fixture])` returned `{"command":"check","status":"error","coverage":"semantic","semantic_complete":false,"checked":1,"files":1,"errors":1,"files_with_errors":0,"diagnostics":[...,"code":"E-REPO-HYGIENE",...]}`.
  - Read-only check of `sh scripts/check/check-repo-hygiene.shs` confirmed repo-wide forbidden-extension violations on `release/1.0.0` (e.g., `scripts/bootstrap/p3b-windows-cache.py`).
- Disposition: **HOLD `verification_pending`**. Unsatisfied criteria: exact CLI success JSON (`checked=1, files=1, errors=0, files_with_errors=0, coverage=semantic, semantic_complete=true`), final marker, exit 0, and clean stderr on an admitted native runner.

### 2. `native_test_wrapper_filename_name_max_2026_11_08` (P2 — HOLD)

- Authored helper/artifact/owner specs (`SIMPLE_LIB=src <tip-seed> test --mode=interpreter`):
  - `test/01_unit/lib/nogc_sync_mut/test_runner/temp_path_uniqueness_contract_spec.spl`: `9 total, 9 passed, 0 failed` (`RC=0`)
  - `test/01_unit/lib/nogc_sync_mut/test_runner/temporary_artifact_filename_spec.spl`: `3 total, 3 passed, 0 failed` (`RC=0`)
  - `test/01_unit/lib/nogc_sync_mut/test_runner/wrapper_filename_owners_spec.spl`: `7 total, 7 passed, 0 failed` (`RC=0`)
  - All 19 previously `NOT_RUN` authored scenarios pass on `<tip-seed>`. (Also re-executed with `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1` on the test command: 9/9, 3/3, 7/7 `RC=0`, noting `test` executes specs on the interpreter.)
- Long-path live probes (251-byte authored spec path, 166-byte physical `TMPDIR`):
  - Positive spec via `<tip-seed> test`: `1 total, 1 passed, 0 failed` (`RC=0`), `MC/DC: mode=on evidence=absent DEGRADED` (Rust seed lacks MC/DC probe emission).
  - Negative spec via `<tip-seed> test`: `1 total, 0 passed, 1 failed` (`RC=1`), `MC/DC: mode=on evidence=absent DEGRADED`.
  - Positive spec via `<tip-seed> test --mode=native`: `1 total, 1 passed, 0 failed` (`RC=0`), explicitly `degraded=mcdc-unavailable:compiler-lacks-probe-emission`, `MC/DC: NOT COMPLIANT: 1 degraded, 0 without evidence`.
- Disposition: **HOLD `verification_pending`**. Unsatisfied criterion: admitted pure-Simple native test runner executing long-path positive/negative calibrations with enabled default MC/DC (plus core/lib/MCP checks and native smokes) as required by the bug doc.

### 3. `os_crypto_jit_unresolved_symbol_rootcause_2026-07-30` (P2 — HOLD)

- Existing crypto specs (`SIMPLE_LIB=src <tip-seed> test --mode=interpreter`):
  - `test/01_unit/os/crypto/cipher_check_spec.spl`: `1 total, 1 passed, 0 failed` (`RC=0`)
  - `test/01_unit/os/crypto/blake3_kat_spec.spl`: `6 total, 6 passed, 0 failed` (`RC=0`)
  - `test/01_unit/lib/crypto/hotp_totp_kat_spec.spl`: `23 total, 23 passed, 0 failed` (`RC=0`)
- Live strict JIT probe (`SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 <tip-seed> run`):
  - `os.crypto.blake3.{blake3}([1, 2, 3])` -> `blake3_len=32`, `RC=0`, zero unresolved external symbol / JIT fallback messages.
  - Note: `os.crypto.hotp.{hotp_sha1_bytes}` is private (compile error on direct import from an external script); `src/lib/common/zzprobe/trivial.spl` no longer exists.
- Disposition: **HOLD `verification_pending`**. Per the 2026-12-08 ARM64 audit and 2026-12-19 `w4-lane-A` gate, pure-Simple self-hosted binary verification of `os.crypto.*` remains pending (`<tip-seed>` is the Rust bootstrap seed).

### 4. `coverage_probe_plan_skips_struct_method_decisions_2026-08-15` (P3 — CLOSED)

- Source wiring confirmed at `src/compiler_rust/driver/src/exec_core.rs:819,854-856,1217,1632-1634` (`lower_to_mir_jit_with_coverage` wired with `is_coverage_enabled()` and file path).
- Live `SIMPLE_COVERAGE=1` probe on `<tip-seed>` with free fn `check_free` (line 2), struct-body method `Receipt.is_valid` (line 11), and `impl Receipt: is_large` (line 17):
  - Strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 SIMPLE_COVERAGE=1`): `B4_BOTH_OK`, `RC=0`, `total_decisions: 11, covered_decisions: 4, total_conditions: 14, covered_conditions: 2`.
    - Line 2 (`check_free`): `true=1, false=1`
    - Line 11 (`Receipt.is_valid`): `true=1, false=2` (and condition 0: `2,1`; condition 1: `1,1`)
    - Line 17 (`impl Receipt: is_large`): `true=1, false=1`
    - Honest scope note: `lines` / `functions` summary tables remain `0/0` under JIT (JIT coverage lowering instruments decisions and conditions only).
  - Interpreter (`SIMPLE_COVERAGE=1 --mode=interpreter`): `B4_BOTH_OK`, `RC=0`, `total_lines: 11, covered_lines: 11, total_functions: 4, covered_functions: 4, total_decisions: 4, covered_decisions: 3, total_conditions: 9, covered_conditions: 2`.
- CU-015 `_spec.spl` pair added and verified (`SIMPLE_LIB=src SIMPLE_BINARY=<tip-seed> <tip-seed> test --mode=interpreter`):
  - `test/01_unit/compiler/mir/coverage_struct_method_decisions_repro_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`, `outcome=OK`)
  - `test/01_unit/compiler/mir/coverage_struct_method_decisions_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`, `outcome=OK`)
  - Both use `std.spec.engine_probe.run_under_engine` to run strict JIT and interpreter probes out-of-process, restore `SIMPLE_JIT_STRICT` / `SIMPLE_COVERAGE` / `SIMPLE_COVERAGE_OUTPUT` via `env_remove_process` when originally unset, clean up temp directories before assertions, and assert `not err.contains("whole module dropped to the interpreter")` on strict JIT.
- Prior Rust unit test receipt preserved: `mir::lower::tests::coverage_tests` 12/12 PASS (2026-12-10 W8-8). Note: original `vulkan_presenter.spl` module was previously removed from `src/lib/nogc_sync_mut/gpu/engine2d/`.
- Disposition: **CLOSED (`fixed`)**, `allowed_route_complete` (`configuration_specific`, `stage=seed`, `execution=jit` + `interpreter`).
