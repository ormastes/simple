# Evidence: `stage2_bare_tuple_return_type_index_arity_2026-11-07` (2026-12-22)

- Bug ID: `stage2_bare_tuple_return_type_index_arity_2026-11-07`
- Lane: Lane 12 (`work/goal-w4-bare-tuple-arity-20261222`, base `db3a96212122f81ec96c3d548ad499688c3a93c2`)
- Lifecycle verdict: **kept `verification_pending`** (no-compile lane; Stage-2/3 native bootstrap verification cannot run here)
- Seed binary used: `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe` (`sha256: f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, dated `2026-12-10`, `--mode=interpreter`)

## 1. Remaining bare `-> tuple:` audit on `origin/release/1.0.0` (`db3a96212122f81ec96c3d548ad499688c3a93c2`)

`git grep -n -e "-> tuple:" origin/release/1.0.0 -- src/` matched **95** lines total:
- `src/compiler_rust/`: **3** lines (1 comment in `type_resolver.rs:1179`, 2 Rust test strings in `destructure_arity_mismatch.rs:181-182`).
- Pure-Simple `src/` (`src/lib/` + `src/os/`): **92** declarations (down from `126` reported in 2026-11-07). Zero in `src/compiler/` or `src/app/`.
  - `src/os/crypto`: 27
  - `src/lib/nogc_sync_mut/cli`: 21
  - `src/lib/gc_async_mut/http` (+ `auth`): 9
  - `src/lib/nogc_async_mut/http` (+ `auth`): 9
  - `src/lib/gc_async_mut/cli`: 8
  - `src/lib/nogc_async_mut/cli`: 8
  - `src/lib/nogc_sync_mut/http` (+ `auth`): 6
  - `src/lib/nogc_sync_mut/stomp`: 2
  - `src/lib/common/crypto`: 2
- Additional `-> tuple?:` optional declarations in `src/lib/`: **15** (not matched by `-> tuple:`).

### Body-shape classification of the 92 pure-Simple `-> tuple:` declarations

- **64** contain direct tuple literals in their own function body (`tail`, `return`, `if`/`else`, `while`/`for`).
- **28** do **not** contain a direct top-level/`If` tuple literal:
  - **2** `MatchCase` tuple-literal fallbacks: `src/os/crypto/ml_kem_kpke.spl:543` (`kpke_keygen_params`) and `:549` (`kpke_keygen_params_simd`) — previously collapsed to `Tuple([])`; **fixed in this branch**.
  - **18** forwarding wrappers returning calls to other `-> tuple:` functions: `src/os/crypto/ml_kem.spl` (12), `src/os/crypto/ml_kem_kpke.spl` (3), `src/os/crypto/slh_dsa.spl` (3) — still return `Tuple([])` until explicit annotations or interprocedural inference land.
  - **8** local-variable / helper-return CLI functions: `src/lib/{gc_async_mut,nogc_async_mut,nogc_sync_mut}/cli/utilities.spl` (`simple_cli_with_flags`, `parse_and_validate`, 6 total) and `src/lib/nogc_sync_mut/cli/{commands,flags}.spl` (`get_command`, 2 total, returning element extracted from `parser[5]` initialized to `nil`).

## 2. Minimal HIR fix in this branch

In `src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl` (`bare_tuple_literal_elements_v1`):
- Added `case ExprKind.IfChain(arms, else_):` — the parser emits `ExprKind.IfChain` (not `ExprKind.If`) for `if`/`else` expressions, so functions returning tuple literals only from `if`/`else` branches previously collapsed to `Tuple([])`.
- Added `case ExprKind.MatchCase(_, arms):` — handles `match` expressions whose arms return tuple literals (e.g., `kpke_keygen_params` `Err(_): ([], [], [], [], [])` -> arity 5).

Both arms mirror the existing `ExprKind.IfChain` and `ExprKind.MatchCase` handling in `scan_ast_expr_for_returns` in the same file.

## 3. Interpreter test verification

Executed with `SIMPLE_LIB=src` and `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe test <spec> --mode=interpreter`:

1. `test/01_unit/compiler/hir/bare_tuple_return_arity_infer_spec.spl`:
   ```
   SPEC FILE VERDICT: test/01_unit/compiler/hir/bare_tuple_return_arity_infer_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0
   ```
2. `test/01_unit/compiler/hir/bare_tuple_return_contract_spec.spl` (new prevention/contract spec):
   ```
   SPEC FILE VERDICT: test/01_unit/compiler/hir/bare_tuple_return_contract_spec.spl outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0
   ```
   Before the `IfChain`/`MatchCase` fix, `bt_nested_if` returned `0:` (failed); after the fix it returns `3:int,text,any` (passed). Also pins the known limitation that `infer_simple_type_name_ast` emits `any` for `BoolLit` and local `var` bindings, and that forwarding-call `-> tuple:` wrappers stay at arity `0:`.
3. `test/01_unit/lib/editor/editor_tuple_return_arity_spec.spl`:
   ```
   SPEC FILE VERDICT: test/01_unit/lib/editor/editor_tuple_return_arity_spec.spl outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0
   ```
4. `test/01_unit/compiler/mir/stage3_closure_lowering_fixes_spec.spl`:
   ```
   error: semantic: ambiguous type `BlockId`: defined in src\compiler\50.mir\mir_instruction_support.spl, src\compiler\70.backend\backend\mir_test_builder_full.spl
   SPEC FILE VERDICT: test/01_unit/compiler/mir/stage3_closure_lowering_fixes_spec.spl outcome=ERROR declared>=5 executed=0 passed=0 failed=0 skipped=0 blocked=0 dropped=0
   ```
   Unrelated pre-existing `BlockId` ambiguity on the stale interpreter seed; no `fail` receipt recorded for this bug.

## 4. Why this bug stays `verification_pending`

- Originated in Stage-2/3 native bootstrap run13 (`27` fatal MIR `"tuple index N is out of range for a 0-element tuple"` errors).
- Prior investigation log explicitly notes `BLOCKED-NATIVE: native phase2/3 run still needed`.
- No heavy compiler build or native Stage-2/3 verification was permitted in this lane (`W2-2` owns the sole heavy compile slot).
- `18` forwarding-call wrappers and `8` local/helper `-> tuple:` declarations remain unannotated / uninferred at arity 0 when lowered without interprocedural inference.
