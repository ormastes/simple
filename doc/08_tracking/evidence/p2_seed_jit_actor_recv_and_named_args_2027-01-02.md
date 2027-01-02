# Evidence: Seed JIT Actor `recv()` and Function-Value Named Arguments (2027-01-02)

- Date: 2027-01-02
- Platform: `linux-x86_64`
- Code commit SHA: `2db6bd1cbbf56bb90bae5b4eff4760066bde97be`
- Seed binary digest (`target/release/simple`): `sha256:01556c6179c614405f79a5ff2a09ba37e03f73e0a5bdb1abcda876d9a8879fa2`

## Bug 1: `seed_jit_actor_recv_wrong_value_2026-12-31` (P2)

### Root Cause
1. In `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`, `spawn`, `join`, and `reply` were lowered to `HirExprKind::BuiltinCall`, while `send(actor, msg)` and `recv()` were missing and fell through as unresolved global function calls returning `-1` (`<value:0xffffffffffffffff>`).
2. In `src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs`, `"send"` and `"recv"` had no `MirInst::ActorSend` / `MirInst::ActorRecv` lowering, and `"reply"` passed unboxed scalars and returned raw `0` instead of tagged `RuntimeValue::NIL` (`3`).
3. In `src/compiler_rust/runtime/src/value/actors.rs`, `rt_actor_try_send` / `rt_actor_recv` / `rt_actor_reply` only encoded inline 48-byte `RuntimeTransferPacket` payloads and dropped text, boxed float/u64, list, and composite messages, and used `source_domain = TransferDomain::Actor` on actor-to-actor sends which `boundary_allowed()` rejected.

### Before-Fix Reproduction (RED)
Running `fn w(): print recv(); fn main(): val h = spawn w(); val a = send(h, <msg>); val j = join(h)` on the base seed:
- Interpreter (`SIMPLE_EXECUTION_MODE=interpreter`): printed `5` (rc=0).
- Strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`): printed `<value:0xffffffffffffffff>` (rc=0) for `5`, `"hello"`, and `[1, 2, 3]`.

### Fix
- `src/compiler_rust/compiler/src/value.rs`, `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`: added `BUILTIN_SEND` / `BUILTIN_RECV` and lowered unshadowed, non-extern `send(actor, msg)` (`TypeId::NIL`) and `recv()` (`TypeId::ANY`) to `HirExprKind::BuiltinCall`.
- `src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs`: lowered `"send"` and `"recv"` to `MirInst::ActorSend` and `MirInst::ActorRecv`, boxing scalar message arguments via `box_arg_for_any_param` for both `"send"` and `"reply"` and returning tagged `RuntimeValue::NIL` (`3`).
- `src/compiler_rust/common/src/actor.rs`, `src/compiler_rust/runtime/src/value/channels.rs`, `src/compiler_rust/runtime/src/value/actors.rs`, `src/compiler_rust/compiler/src/interpreter_helpers_option_result.rs`: added `Message::EncodedTransfer(Vec<u8>)`, reused `RuntimeEncodedCopy` (text, float, u64) and a verified wire codec around `RuntimeChannelGraph` (lists, byte/word/f64 arrays, tuples, dicts, structs, objects, enums, wide ints, units) with envelope/magic/checksum/depth/budget checks while keeping fail-closed rejection for forged pointers (`0x1001`/`0x1004`), closures, and cycles, and enabled cross-actor sends (`TransferDomain::Thread -> TransferDomain::Actor`).

### Post-Fix Verification (GREEN)
- `cargo test -j 2 -p simple-runtime --lib value::actors`: 24/24 PASS (including text isolation, list/float/bool isolation, and actor-to-actor forwarding).
- `cargo test -j 2 -p simple-compiler --test jit_actor_recv_repro`: 4/4 PASS.
- `cargo test -j 2 -p simple-compiler --test jit_spawn_function_call_repro`: 3/3 PASS.
- `test/01_unit/compiler/seed/seed_jit_actor_recv_wrong_value_repro_spec.spl`: 3/3 PASS (interpreter), 3/3 PASS (strict JIT).
- `test/01_unit/compiler/seed/seed_jit_actor_recv_wrong_value_prevention_spec.spl`: 3/3 PASS (interpreter), 3/3 PASS (strict JIT).
- `test/01_unit/compiler/seed/seed_jit_spawn_caller_values_spec.spl`: 19/19 PASS (interpreter), 19/19 PASS (strict JIT).

## Bug 2: `seed_named_args_of_function_value_bound_by_position_2026-12-31` (P2)

### Root Cause
1. In `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs` and `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`, named arguments passed to function values (lambdas, `fn(..)` literals, aliases, callback parameters, callable struct/labeled-tuple fields, list elements, call results, and module-level value globals) were not refused at compile time; the JIT silently bound them by position while untyped nested `fn`s also bound by position.
2. In `src/compiler_rust/driver/src/exec_core.rs`, `src/compiler_rust/compiler/src/interpreter_call/mod.rs`, and `src/compiler_rust/compiler/src/interpreter_method/mod.rs`, interpreter mode bound function-value calls by runtime parameter names (or ignored unknown names) instead of refusing them per Decision 35.

### Before-Fix Reproduction (RED)
Running `val f = \x, y: x * 10 + y; print f(y: 5, x: 1); print f(q: 5, x: 1)` on the base seed:
- Interpreter: printed `15` and `10` (rc=0).
- Default mode: printed `51` and `51` (rc=0).
- Strict JIT: printed `51` and `51` (rc=0).

### Fix
- `src/compiler_rust/compiler/src/hir/lower/error.rs`, `src/compiler_rust/compiler/src/hir/lower/mod.rs`: added `NAMED_ARG_FUNCTION_VALUE_MARKER` (`[E-NAMED-ARG-FUNCTION-VALUE]`) and `named_arg_function_value_message` carrying `LOWERING_TYPE_ERROR_TAG` (`error[E1003]`).
- `src/compiler_rust/compiler/src/hir/lower/context.rs`, `stmt_lowering.rs`, `lowerer.rs`, `module_lowering/module_pass.rs`, `expr/calls.rs`, `expr/mod.rs`:
  - Recorded nested `fn` parameter names in `FunctionContext::nested_fn_param_names` (not propagated to aliases) and bound named arguments (with defaults) for both typed and untyped nested `fn`s called by their own name.
  - Recorded module-level `val`/`var`/`const`/`static` bindings in `Lowerer::module_value_globals`.
  - Refused named arguments with `[E-NAMED-ARG-FUNCTION-VALUE]` for lambdas, `fn(..)` literals, aliases, callback parameters, callable struct/class/labeled-tuple fields, list elements, call results, and module-level value globals.
- `src/compiler_rust/driver/src/exec_core.rs`: propagated `[E-NAMED-ARG-FUNCTION-VALUE]` in both `reject_static_type_errors_in_interpreted_code` (compile-time pre-check in interpreter mode) and `jit_failure_must_propagate` (hard error in default/JIT modes).
- `src/compiler_rust/compiler/src/interpreter_call/mod.rs`, `src/compiler_rust/compiler/src/interpreter_method/mod.rs`: refused named arguments with `[E-NAMED-ARG-FUNCTION-VALUE]` on `Value::Lambda`, expression/field `Value::Function`, and local/parameter `Value::Function` calls that are not a nested `fn` called by its own name.

### Post-Fix Verification (GREEN)
- `cargo test -j 2 -p simple-compiler --test seed_named_args_function_value`: 5/5 PASS.
- `cargo test -j 2 -p simple-driver --lib exec_core`: 57/57 PASS.
- `test/01_unit/compiler/seed/seed_named_args_function_value_repro_spec.spl`: 2/2 PASS (interpreter), 2/2 PASS (strict JIT); verifies refusal in interpreter, default, and JIT modes.
- `test/01_unit/compiler/seed/seed_named_args_function_value_prevention_spec.spl`: 2/2 PASS (interpreter), 2/2 PASS (strict JIT); verifies all 10 function-value shapes refused and nested `fn` / declared `fn` / method / constructor / positional calls preserved across interpreter, default, and JIT modes.
- `test/01_unit/compiler/hir/lambda_named_arg_refusal_repro_spec.spl`: 5/5 PASS.
- `test/01_unit/compiler/hir/lambda_named_arg_refusal_prevention_spec.spl`: 3/3 PASS.
