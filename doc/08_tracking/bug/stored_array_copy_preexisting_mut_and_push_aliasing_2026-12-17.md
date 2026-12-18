# Stored-array copy: pre-existing mut-param and struct-push aliasing cases

- **Date:** 2026-12-17 (narrowed 2026-12-18)
- **Status:** OPEN (P2) — narrowed to Case (3) (`mut` parameter rebinding writeback ABI)
- **PR:** #17960 (`work/rel100-copy-planner-fixfwd-20261216`) review finding; Cases (1), (2), (4) fixed in `work/p2-mut-push-alias-20261218` (`b0e9a8eec42b3c0d92a43d904e601d99708fa687`)
- **Component:** `src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs` (Case 3: Cranelift/LLVM function ABI)

## Summary

Four same-as-base (`49f747e0fc7`) compiled-lane (JIT) mismatches vs the interpreter identified during the independent review of PR #17960:

1. **FIXED (`b0e9a8eec42b3c0d92a43d904e601d99708fa687`) — `g(b, b)` with overwritten `mut xs`:** passing the same array/value-struct twice where a `mut` or written sibling parameter aliases a non-`mut` by-value parameter (`g(b, b) -> 292`, `rdw(b, b) -> 23`, `g_struct(s, s.data) -> 23`), even when the caller has no trailing write after the call. Fixed in `StoredArrayCopyPlanner::plan_expr` (`stored_array_copy.rs`).
2. **FIXED (`b0e9a8eec42b3c0d92a43d904e601d99708fa687`) — `h.absorb(h.items)`:** passing a field of a receiver as a non-`mut` argument to a `me` method on the same receiver (`h`), where the receiver mutates an overlapping path (`h.absorb(h.items) -> 231`, `h.absorb_struct(h.v) -> 231`). Narrowed with `owner_method_may_write` so read-only `fn` methods and disjoint-field `me` methods (`h.bump_tag(h.items)`) keep 0 `rt_array_copy` emissions.
3. **OPEN — Reassigned `mut` parameter not reaching caller:** reassigning a `mut` array/struct parameter inside a callee (`fn reset(mut xs: [i64]): xs = [7]; reset(b)`) fails to propagate the new binding back to the caller on the compiled lane (`1` vs `7`). Requires Cranelift/LLVM `mut`-parameter writeback ABI support (blocker `blk_mut_param_reassign_writeback_abi_20261218`), intentionally left out of `work/p2-mut-push-alias-20261218`.
4. **VERIFIED ALREADY PASSING (`b0e9a8eec42b3c0d92a43d904e601d99708fa687`) — Pushing a struct then mutating the source:** `xs.push(v); v.data[0] = 2` isolates the pushed value-struct array field (`12` vs `12`) and is pinned in `src/compiler_rust/compiler/tests/stored_array_mut_and_push_aliasing.rs`.

## Verification (`b0e9a8eec42b3c0d92a43d904e601d99708fa687`, `windows_x86_64`)

- `rustup run stable-x86_64-pc-windows-gnu cargo test -p simple-compiler --lib mir::lower::tests`: 1070 passed; 0 failed; 2 ignored.
- `rustup run stable-x86_64-pc-windows-gnu cargo test -p simple-compiler --test stored_array_mut_and_push_aliasing --test stored_array_values --test value_struct_param_escape_copy --test value_struct_copy_paths --test lexer_in_place_advance_copy_count`:
  - `stored_array_mut_and_push_aliasing`: 7 passed; 0 failed
  - `stored_array_values`: 20 passed; 0 failed
  - `value_struct_param_escape_copy`: 8 passed; 0 failed
  - `value_struct_copy_paths`: 7 passed; 0 failed
  - `lexer_in_place_advance_copy_count`: 6 passed; 0 failed
