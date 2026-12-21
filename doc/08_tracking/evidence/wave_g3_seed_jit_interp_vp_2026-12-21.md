# Wave G3 Verification Evidence — Seed Interpreter & JIT `done`-Claim / Semantics VP Bugs (2026-12-21)

- **Lane:** Wave G3 (`work/rel100-carbon-wave-g3-seed-jit-interp-vp-20261221`)
- **Base commit (`G_BASE`):** `c23de26135515b4a9963467718abc1f849deb40d`
- **Host / environment:** `linux_aarch64` (NVIDIA GB10)
- **Tip Rust seed binary:** `<tip-seed>` (SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`)
- **Cargo runs:** None (per Wave G rule; live verification used `<tip-seed>` directly with `SIMPLE_LIB=<worktree>/src`).

## Summary

| Bug ID | Priority | Scope | Disposition | Live Evidence Summary |
|---|---|---|---|---|
| `seed_interp_ide_interaction_evidence_bool_value_field_2026-11-22` | P2 | `configuration_specific/reviewed`, `stage=seed` | **CLOSED (P2)** | `ide_interaction_evidence_spec.spl` 1/1 PASS (RC=0); new `record_unit_param_rejects_bool_spec.spl` 2/2 PASS (RC=0); direct seed-interp probe rejects `bool` for `unit Count: i64` parameter with `expected unit type 'Count', got non-unit value of type 'bool'` (RC=1). |
| `jit_struct_argument_call_cost_2026-12-01` | P2 | `configuration_specific/reviewed`, `execution=jit` | **CLOSED (P2)** | `jit_struct_argument_call_cost_spec.spl` 2/2 PASS (RC=0); `js_string_code_unit_spec.spl` 26/26 PASS (RC=0); strict Cranelift JIT fixture (3 runs) `at16=2 at64=3 wrap=2/3/2 getn=1 chk=true`; full doc bench (100k calls, n=1024/16384/131072) `at16=2/2/3 at64=2/2/3 wrap=2/2/3 js_unit=12 char_code=11 js_len=1 bump=333 chk=true`. |
| `seed_value_match_no_arm_yields_nil_2026-11-02` | P2 | `configuration_specific/reviewed`, `stage=seed` | **CLOSED (P2)** | `match_no_arm_fails_spec.spl` 20/20 PASS (RC=0); new `seed_tail_match_no_arm_fails_spec.spl` 3/3 PASS (RC=0); `b00_nomatch.spl` and all non-exhaustive forms (`val`, implicit tail text/int, statement, void tail) fail closed (RC=1) on both interpret and strict JIT across `SIMPLE_SAFETY_PROFILE=default/critical/dev`. |
| `interp_private_names_leak_across_modules_2026-11-05` | P2 | `configuration_specific/reviewed`, `stage=seed` | **HELD (`verification_pending`)** | Braced, glob, and no-import calls are blocked (RC=1) and `private_fn_call_visibility_spec.spl` passes 3/3 (RC=0), **but** aliased dotted import (`use app.sub.lib_mod.secret_helper as sh; print sh()`) still prints `42` with **RC=0** on the seed interpreter (blocked RC=1 on strict JIT), and `evaluation_helpers.rs:329` still inserts non-`main` `Node::Function` into `global_functions` with no visibility check. |

---

## 1. `seed_interp_ide_interaction_evidence_bool_value_field_2026-11-22` — CLOSED (P2)

- **Existing spec:** `SIMPLE_LIB=<worktree>/src <tip-seed> test test/03_system/app/ide/feature/ide_interaction_evidence_spec.spl --mode=interpreter`
  - Result: `SPEC FILE VERDICT: ... outcome=OK declared>=1 executed=1 passed=1 failed=0` (`RC=0`, 818ms).
- **Direct boundary probe (seed interpreter):**
  - Program: `unit Count: i64; fn take_count(limit: Count) -> i64: limit.value; fn main(): print take_count(false)`
  - `SIMPLE_EXECUTION_MODE=interpreter`: `error: semantic: in call to take_count (declared at line 2): parameter 'limit': expected unit type 'Count', got non-unit value of type 'bool' (set SIMPLE_DEBUG_FIELD_ACCESS=1 for the calling frames)` (`RC=1`).
  - Note (honesty, outside this seed-interpreter bug's scope): under `SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit`, the same probe prints `0` (`RC=0`).
- **New CU-015 prevention spec:** `test/01_unit/compiler/interpreter/record_unit_param_rejects_bool_spec.spl` (uses `std.spec.engine_probe.run_under_engine`, temp files under `get_temp_dir()`, cleaned up before `expect(...)`)
  - Result: `2 total, 2 passed, 0 failed` (`RC=0`).
- **CU-015 close evidence:**
  - `reproducer=test/03_system/app/ide/feature/ide_interaction_evidence_spec.spl`
  - `prevention=test/01_unit/compiler/interpreter/record_unit_param_rejects_bool_spec.spl`

## 2. `jit_struct_argument_call_cost_2026-12-01` — CLOSED (P2)

- **Existing spec 1:** `SIMPLE_LIB=<worktree>/src SIMPLE_BINARY=<tip-seed> SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit <tip-seed> test test/01_unit/compiler/jit_struct_argument_call_cost_spec.spl`
  - Result: `2 total, 2 passed, 0 failed` (`RC=0`).
- **Existing spec 2:** `SIMPLE_LIB=<worktree>/src SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit <tip-seed> test test/01_unit/lib/js/js_string_code_unit_spec.spl`
  - Result: `26 total, 26 passed, 0 failed` (`RC=0`).
- **Direct fixture runs (`test/01_unit/compiler/fixtures/jit_struct_argument_call_cost_main.spl`, `SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit`):**
  - Run 1: `chk=true`, `values u0=97 u4=101 oob=-1 len=10 bumped=111 orig_bump=10 wrap_mut=99 orig_wmut=10 elem=77 orig_elem=77`, `at16_ns=2 at64_ns=3 wrap_at64_ns=2 getn_ns=1` (`RC=0`).
  - Run 2: `at16_ns=2 at64_ns=3 wrap_at64_ns=3 getn_ns=1` (`RC=0`).
  - Run 3: `at16_ns=2 at64_ns=3 wrap_at64_ns=2 getn_ns=1` (`RC=0`).
  - No `falling back to interpreter` stderr lines.
- **Full bug-doc benchmark (100,000 calls, `SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit`):**
  - `n=1024`: `at16=2 at64=2 wrap=2 js_unit=12 char_code=11 js_len=1 bump=333 chk=true`
  - `n=16384`: `at16=2 at64=2 wrap=2 js_unit=12 char_code=11 js_len=1 bump=333 chk=true`
  - `n=131072`: `at16=3 at64=3 wrap=3 js_unit=12 char_code=11 js_len=1 bump=333 chk=true`
  - `js_string_unit_at` on ASCII (12 ns/op) matches raw `char_code_at` (11 ns/op), down from 110–287 ns/op; `at16`/`at64`/`wrap_at64` are 2–3 ns/op (down from 286–1,385 ns/op); `js_string_length` is 1 ns/op (down from 223–1,203 ns/op).
- **Honest scope notes:**
  - Mutating callee `bump` retains its inherent heap-boxed private-copy floor (`333 ns/op` on GB10) while preserving value semantics (`ctr.n == 10`, `chk=true`).
  - Self-hosted `src/compiler/50.mir/_MirLowering/function_lowering.spl` (`struct_param_read_only_leaf_v1`) call-tree parity remains a separate deferred follow-up outside this `execution=jit` seed bug.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/jit_struct_argument_call_cost_spec.spl`
  - `prevention=test/01_unit/lib/js/js_string_code_unit_spec.spl`

## 3. `seed_value_match_no_arm_yields_nil_2026-11-02` — CLOSED (P2)

- **Existing spec:** `SIMPLE_LIB=<worktree>/src SIMPLE_TEST_BINARY=<tip-seed> SIMPLE_BIN=<tip-seed> <tip-seed> test test/01_unit/compiler/control_flow/match_no_arm_fails_spec.spl --mode=interpreter`
  - Result: `20 total, 20 passed, 0 failed` (`RC=0`), covering statement and `val`-form expression probes on both interpreter and JIT.
- **New CU-015 prevention spec:** `test/01_unit/compiler/control_flow/seed_tail_match_no_arm_fails_spec.spl` (uses `std.spec.engine_probe.run_under_engine`, temp files under `get_temp_dir()`, cleaned up before `expect(...)`)
  - Covers implicit-tail text match, implicit-tail integer match, and wildcard `case _:` control in both `interpret` and `jit` modes.
  - Result: `3 total, 3 passed, 0 failed` (`RC=0`).
- **Exact repro fixture `test/fixtures/repro/verify_sweep2/b00_nomatch.spl`:**
  - `SIMPLE_EXECUTION_MODE=interpreter`: `error: semantic: ... invalid pattern: match statement exhausted without matching any pattern for str value z` (`RC=1`).
  - `SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit` across `SIMPLE_SAFETY_PROFILE=default`, `critical`, and `dev`: `panic: invalid pattern: match expression exhausted without matching any pattern (no arm matched); match at line 2` (`RC=1`).
- **Other direct probes (`val`, implicit tail int `ipick(5)`, statement `match`, void tail `vpick`, wildcard `case _:`):**
  - All 5 non-exhaustive shapes exit `RC=1` with exhaustion diagnostic on both interpreter and strict JIT; wildcard returns `r=9` (`RC=0`) on both.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/control_flow/match_no_arm_fails_spec.spl`
  - `prevention=test/01_unit/compiler/control_flow/seed_tail_match_no_arm_fails_spec.spl`

## 4. `interp_private_names_leak_across_modules_2026-11-05` — HELD (`verification_pending`)

- **Classification added:** `configuration_specific`, `toolchain.bootstrap_seed`, `implementation`, `reviewed`, `SEL: primary stage=seed` (plus `seed_interp` and `seed_jit` selector groups).
- **Existing spec:** `SIMPLE_LIB=<worktree>/src SIMPLE_BINARY=<tip-seed> <tip-seed> test test/01_unit/compiler/95.interp/interpreter/private_fn_call_visibility_spec.spl --mode=interpreter`
  - Result: `3 total, 3 passed, 0 failed` (`RC=0`).
- **Live repro matrix on `<tip-seed>` (private `fn secret_helper() -> i64: 42` in `app/sub/lib_mod.spl`):**
  - `app/main_braced.spl` (`use app.sub.lib_mod.{secret_helper}`), interpreter: blocked with `error: semantic: private fn 'secret_helper' ... is not visible` (`RC=1`).
  - `app/main_glob.spl` (`use app.sub.lib_mod.*`), interpreter & strict JIT: blocked (`RC=1`).
  - `app/main_noimport.spl` (calls `open_api()` then `secret_helper()`), interpreter: prints `42` from `open_api()`, then blocks `secret_helper()` (`RC=1`); strict JIT: blocked (`RC=1`).
  - **`app/main_alias.spl` (`use app.sub.lib_mod.secret_helper as sh; print sh()`):**
    - **Seed interpreter: LEAKS — prints `42`, `RC=0`.**
    - Strict Cranelift JIT: blocked (`RC=1`).
  - `app/sub/sibling.spl` (same-directory sibling), interpreter: prints `42` (`RC=0`, compat mode).
  - `app/main_api.spl` (calls `pub fn open_api()`), interpreter: prints `42` (`RC=0`).
- **Why HELD:** The aliased dotted import form (`use app.sub.lib_mod.secret_helper as sh`) still leaks private `fn secret_helper` across modules with exit `0` in the seed interpreter, and `src/compiler_rust/compiler/src/interpreter_module/module_evaluator/evaluation_helpers.rs:329` still inserts every non-`main` `Node::Function` into `global_functions` without checking visibility.
