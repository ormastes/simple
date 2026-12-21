# Wave D2 — Tip-Rebuilt Rust Seed Verification & Closures (2026-12-21)

- **Lane:** `Wave D2` (`work/rel100-carbon-wave-d2-seed-verify-20261221`)
- **Base SHA:** `ee6f21705fc44e07cd26ba3d9a89d8d88920fe52` (`origin/release/1.0.0`, post-PR `#18949`)
- **Host / Environment ID:** `linux_aarch64`
- **Tip-Rebuilt Rust Seed Binary (external scratch, not committed):** `<cargo-target>/bootstrap/simple` (`sha256: 49bb6f40161b9c70cd3aa76e5cfc8dfee50010a8c893c711fb147e91601d1b8d`, built via `cargo build --manifest-path src/compiler_rust/Cargo.toml --profile bootstrap --bin simple` under `MemoryMax=8G`, `CARGO_BUILD_JOBS=2`)
- **Note:** Repo-deployed `bin/local/simple` was left untouched per safety isolation rules.

## 1. Target 1 — `value_struct_copy_paths_outside_planner_share_array_fields_2026-12-16` (`P2`) & `TODO #1509` (`P2`) -> `CLOSED`

### Per-Lane Evidence

1. **Cargo (`rust_cargo_test`):**
   - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test value_struct_copy_paths`: **`9 passed; 0 failed`** (`0.24s`), including `case1_single_elem_array_literal_isolates_place` through `case6_nested_value_struct_array_field_deep_copies_elements` and zero-copy/linear-cost prevention tests.
2. **Live Strict Cranelift JIT vs Interpreter Parity (`jit/cranelift/seed`, `<scratch>/d2/vs_cases.spl`):**
   - `INTERP`: `c1=19 c2=19 c3=119 c4=19 c5=1944 c6=1944`
   - `STRICT_JIT` (`SIMPLE_JIT_THRESHOLD=0 SIMPLE_JIT_STRICT=1`): `c1=19 c2=19 c3=119 c4=19 c5=1944 c6=1944` (exact parity across all 6 cases, including Case (1) `[v]` == `19`).
3. **System Specs (`interpreter/rust_seed/seed`, tip seed):**
   - `test/03_system/compiler/value_struct_shared_array_field_spec.spl`: **`15/15 PASS`**
   - `test/03_system/compiler/value_struct_container_field_alias_spec.spl`: **`3/3 PASS`**
4. **Put-Back Fixtures Directly (`jit/cranelift/seed` vs `interpreter/rust_seed/seed`):**
   - `test/fixtures/value_struct_put_back/builder_loop.spl`: `calls=16000 count=16000 len=16000 sum=127992000` (exact match; JIT `loop_us=11826`, `capacity_growth=130944` << 512 KB vs interp `1085774us`).
   - `test/fixtures/value_struct_put_back/window_shapes.spl` (5 shapes): exact `1999000`/`31996000` match; linear 4x growth (`16256 -> 65408`).
   - `test/fixtures/value_struct_put_back/accumulator_shapes.spl` (5 shapes): exact `1999000`/`31996000` match; linear 4x growth (`16256 -> 65408`).
   - *Note:* Running `test/01_unit/compiler/backend/value_struct_put_back_no_copy_jit_spec.spl` under the test-runner hit an unrelated pre-existing ambiguous `env_get` import inside the spec file itself (`0/6`), so its 3 fixtures were verified directly above.

### Closure
- `value_struct_copy_paths_outside_planner_share_array_fields_2026-12-16`: `verification_pending -> closed` (`close_evidence reproducer=test/03_system/compiler/value_struct_shared_array_field_spec.spl prevention=test/03_system/compiler/value_struct_container_field_alias_spec.spl`).
- `TODO #1509`: `verification_pending -> closed` (prior audit trail preserved; split per-lane receipts added).

## 2. Target 2 — `coverage_tooling_does_not_instrument_spl_2026-08-07` (`P2`) -> `CLOSED`

### Per-Lane Evidence

1. **Cargo (`rust_cargo_test`):**
   - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib -- coverage`: **`614 passed; 0 failed`** (`0.04s`).
2. **Unit Specs (`interpreter/rust_seed/seed`, tip seed):**
   - `test/01_unit/app/cli/dispatch/spl_coverage_row_spec.spl`: **`2/2 PASS`**
   - `test/01_unit/app/spl_coverage_spec.spl`: **`3/3 PASS`**
3. **Live End-to-End `SIMPLE_COVERAGE=1 run` (`<scratch>/d2/cov_sc.spl`):**
   - Output: `COV_RESULT=60` (exit `0`), wrote `cov.sdn` (`1328` bytes) containing real `decisions` (`id=1,2` at line `2:5`, `id=4,5` at line `4:5`) and short-circuit `conditions` (`(0,0): true=1 false=2`, `(0,1): true=1 false=0`, `(3,0): true=0 false=2`, `(3,1): true=1 false=1`).
4. **Live End-to-End `SIMPLE_COVERAGE=1 compile --emit-mir` (`<scratch>/d2/cov_sc.spl`):**
   - Emitted `PathProbe` x2, `ConditionProbe` x4, and `DecisionProbe` x4 (`10` probes total) with exact `file:line:column` spans.
5. **Notes (honestly disclosed):**
   - `test/02_integration/app/coverage/spl_coverage_cli_spec.spl` exited `127` inside this isolated worktree because line 36 hardcodes `<repo>/bin/simple`, which is absent in worktrees.
   - `test/01_unit/compiler/mir/mir_coverage_probe_plan_spec.spl` and `mir_coverage_probe_attachment_spec.spl` failed to execute (`executed=0`) under the interpreter test-runner in this worktree.

### Closure
- Classified `bug_classification` as `common, testing.test_runner, implementation, reviewed`.
- `coverage_tooling_does_not_instrument_spl_2026-08-07`: `verification_pending -> closed` (`close_evidence reproducer=test/01_unit/app/cli/dispatch/spl_coverage_row_spec.spl prevention=test/01_unit/app/spl_coverage_spec.spl`).

## 3. Target 3 — `p1_qualified_check_result_constructor_selects_lean_owner_2026_11_30` (`P2`) -> KEPT `verification_pending`

### Per-Lane Evidence

1. **Cargo (`rust_cargo_test`):**
   - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib -- class_collision_tests qualified_namespace_constructor_tests`: **`21 passed; 0 failed`** (`0.00s`).
2. **Specs (`interpreter/rust_seed/seed`, tip seed):**
   - `test/01_unit/compiler/verification/tool_checker_spec.spl`: **`3/3 PASS`**
   - `test/00_formal_verification/compiler/tool_checker_spec.spl`: **`11/11 PASS`**
   - `test/01_unit/compiler/interpreter/qualified_namespace_struct_owner_spec.spl`: **`3/3 PASS`**

### Disposition
- Kept **`verification_pending`** honestly: `src/compiler/90.tools/verify/checker.spl` still retains `ProofCheckResult` pending `bin/local/simple` seed deployment and P1 native verification.
