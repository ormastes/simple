# Wave R1 Evidence: Value-Struct Closure & Cranelift JIT Re-verification (2026-12-22)

- **Branch:** `work/rel100-carbon-wave-r1-value-struct-close-and-cranelift-jit-20261222`
- **Base (`R_BASE`):** `f44a9429e0d97992418a0350c917d821af11e994`
- **Commit 1 (`FIX_SHA`):** `50bc884df905bd30378e4cabef5ab31179ab9080` (`test/01_unit/compiler/backend/value_struct_put_back_no_copy_jit_spec.spl` import collision fix only; all assertions and bounds intact)
- **Host:** `linux_aarch64` (NVIDIA GB10 GPU)
- **Seed binary:** `<tip-seed>` (frozen bootstrap seed, SHA-256 `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`)
- **Cargo commands run:** none

## 1. Commit 1: `value_struct_put_back_no_copy_jit_spec.spl` import fix

Replaced colliding `use std.spec.step` + `use std.spipe.*` + `use std.io.{process_run, env_get, env_set}` with explicit imports matching `test/03_system/compiler/value_struct_shared_array_field_spec.spl`:

```simple
use std.spec.{describe, it, expect}
use std.nogc_sync_mut.io.process_ops.{process_run, env_mode_pin_save, env_mode_pin_restore}
use std.nogc_sync_mut.io.env_ops.{env_get, env_set}
```

### Test results on `<tip-seed>` (at `50bc884df905bd30378e4cabef5ab31179ab9080`)

| Spec / Command | Result | RC |
|---|---|---|
| `SIMPLE_BIN=<tip-seed> <tip-seed> test test/01_unit/compiler/backend/value_struct_put_back_no_copy_jit_spec.spl` | `outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `SIMPLE_BIN=<tip-seed> <tip-seed> test test/01_unit/compiler/backend/value_struct_put_back_no_copy_jit_spec.spl --mode=interpreter` | `outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `SIMPLE_BIN=<tip-seed> <tip-seed> test test/03_system/compiler/value_struct_shared_array_field_spec.spl` | `outcome=OK declared>=15 executed=15 passed=15 failed=0 skipped=0 blocked=0 dropped=0` | 0 |

## 2. Disposition: `value_struct_stored_twice_shares_array_field_2026-12-15` -> `closed` (`fixed`)

### Direct fixture parity & bounds (`<tip-seed>`)

- `test/03_system/compiler/fixtures/value_struct_shared_array_field/main.spl`: `SIMPLE_EXECUTION_MODE=jit` vs `SIMPLE_EXECUTION_MODE=interpreter` **15/15 lines exact match** (`separate_write=11` .. `put_back_inner_class_copy_before=112`).
- `test/fixtures/value_struct_put_back/builder_loop.spl` (`jit`): `calls=16000 count=16000 len=16000 sum=127992000 loop_us=11534 capacity_growth=130944` (well under 200 ms and 4 MB bounds).
- `test/fixtures/value_struct_put_back/window_shapes.spl` (`jit`): all 5 shapes (`ret`, `optret`, `self`, `nested`, `forread`) linear `small=2000,1999000,16256 large=8000,31996000,65408`.
- `test/fixtures/value_struct_put_back/accumulator_shapes.spl` (`jit`): all 5 shapes (`packpush`, `buflocal`, `locloop`, `sibling`, `packbreak`) linear `small=2000,1999000,16256 large=8000,31996000,65408`.

### Static `rt_array_copy` census (`SIMPLE_DUMP_MIR=1`)

Measured on `test/01_unit/compiler/50.mir/array_literal_release_spec.spl` (`SIMPLE_DUMP_MIR=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_SPEC_ENTRY=1 <tip-seed> run`):

- `mir_fns=7576` (up from 6967 in 2026-12-16 log #7)
- `rt_array_copy=5000` (down from 10184 quadratic #17692, 8676 review-fix, 7945 follow-up; pre-#17607 base was 2566–2567)
- `MirBuilder=8` (vs 7 in logs #8/#9 — no struct-copy explosion)
- `lower_runtime_module_initializers_named=18` (vs +124 delta in log #8)
- `lower_module_guarded_v1=226`
- Unrelated test failure observed in `array_literal_release_spec.spl` (`44/45`): `does not admit an array of text` (`Expected [1, 0] to equal [0, 0]`).

### Tracking updates & dry-run verdict

- Marked `rcpt_q1_seed_put_back_spec_fail_20261222` `stale` (row preserved).
- Removed resolved `blk_put_back_spec_env_get_collision_20261222`.
- Added passing receipts citing `source_sha=50bc884df905bd30378e4cabef5ab31179ab9080`:
  - `rcpt_r1_seed_shared_array_spec_20261222` (15, `jit`, `cranelift`, `seed`)
  - `rcpt_r1_seed_put_back_spec_20261222` (6, `jit`, `cranelift`, `seed`)
  - `rcpt_r1_seed_put_back_fixtures_jit_20261222` (11, `jit`, `cranelift`, `seed`)
- Added `close_evidence reproducer=test/03_system/compiler/value_struct_shared_array_field_spec.spl prevention=test/01_unit/compiler/backend/value_struct_put_back_no_copy_jit_spec.spl`.
- `src/app/tracking/main.spl close --db ... bug value_struct_stored_twice_shares_array_field_2026-12-15 --dry-run`: `verdict: allowed_route_complete`, `rc=0`.
- Transitioned `bugs` status -> `closed`, added `bug_disposition=fixed` and `bug_closure` (`fixed, closed, 2026-12-22`).

## 3. Cranelift JIT P2 VP Re-verification (kept `verification_pending`)

All 4 specs carry `# @jit_spec_entry`. Results on `<tip-seed>` (`source_sha=50bc884df905bd30378e4cabef5ab31179ab9080`):

| Bug | Spec | Strict `cranelift-jit` (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_JIT_STRICT_ALL=1 run`) | Runner `--mode=interpreter` (routes `@jit_spec_entry` -> `cranelift-jit`) | True interpreter (`SIMPLE_EXECUTION_MODE=interpreter SIMPLE_JIT_SPEC_ENTRY=0 run`) |
|---|---|---|---|---|
| `BUG-CAPTURED-F64-LAMBDA-TO-INT-JIT-CRANELIFT-20261209` | `jit_captured_f64_lambda_to_int_spec.spl` | **2/2 PASS** (`rc=0`) | **2/2 PASS** (`rc=0`) | **2/2 PASS** (`rc=0`) |
| `BUG-CAPTURED-F64-LAMBDA-TO-INT-JIT-CRANELIFT-20261209` | `jit_captured_f64_lambda_cast_family_spec.spl` | **7/7 PASS** (`rc=0`) | **7/7 PASS** (`rc=0`) | **7/7 PASS** (`rc=0`) |
| `BUG-CRANELIFT-TRAIT-F32-ARG-WRONG-20261209` | `jit_trait_f32_arg_spec.spl` | **2/2 PASS** (`rc=0`) | **2/2 PASS** (`rc=0`) | **2/2 PASS** (`rc=0`) |
| `BUG-CRANELIFT-TRAIT-F32-ARG-WRONG-20261209` | `jit_trait_f32_arg_family_spec.spl` | **5/5 PASS** (`rc=0`) | **5/5 PASS** (`rc=0`) | **5/5 PASS** (`rc=0`) |

- **Runner `--mode=jit` note:** `<tip-seed> test <spec> --mode=jit` fails harness-side before executing the spec body because `src/app/test_runner_new/main.spl` hits `[jit-fallback]` on unresolved cross-module symbols (`dispatch_frozen_worker`, `qualify_trace_parent_in`), demotes to interpreter, and exits with `test-db lane error: cannot start a test run without a run table` (`rc=1`). Direct strict Cranelift JIT execution (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_JIT_STRICT_ALL=1 <tip-seed> run <spec>`) genuinely executes on `cranelift-jit` (`[jit-spec-entry] ... executed on cranelift-jit`).
- **Remaining criterion:** Both bugs now define explicit `bug_acceptance` (`jit_cranelift` on `primary`, `native_cranelift` on `native_aot`), `bug_scope_selectors` (`native_aot: execution=aot, backend=cranelift`), passing `jit_cranelift` receipts citing `source_sha=50bc884df905bd30378e4cabef5ab31179ab9080`, and `bug_blockers` (`blk_cranelift_native_aot_20261222`).
- `tracking close --db ... --dry-run` verdicts:
  - `BUG-CAPTURED-F64-LAMBDA-TO-INT-JIT-CRANELIFT-20261209`: `verdict: verification_pending`, `missing_criteria: native_cranelift`, `rc=1`.
  - `BUG-CRANELIFT-TRAIT-F32-ARG-WRONG-20261209`: `verdict: verification_pending`, `missing_criteria: native_cranelift`, `rc=1`.
- Both bugs remain `verification_pending` honestly pending qualified Cranelift native AOT verification.
