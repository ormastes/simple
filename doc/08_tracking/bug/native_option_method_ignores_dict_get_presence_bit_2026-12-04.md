# Native `.is_none()` / `.is_some()` / `.unwrap()` ignore the `d.get(k)` presence bit

- **Status:** fixed by the PR that adds this file
- **Area:** `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`
  (`try_lower_option_method`)
- **Spec:** `test/01_unit/compiler/50.mir/dict_get_option_method_presence_spec.spl`

## Symptom

The hand-linked Phase 4 compiler (P4 lane, takeover11) failed `run` and `test`
with `function 'print' not found` and `function 'println' not found`.
`--version` and `native-build` worked.

## Root cause

`d.get(k)` over `Dict<_, i64>` lowers through `dict_get_preserve_flat_nil`
(`expr_dispatch.spl`). The result is a decoded payload-or-nil word plus a
presence bit recorded in `presence_word_locals`. `== nil`, `.?` and `??`
test that bit. The Option methods did not:

- `.is_none()` / `.is_some()` called `rt_is_none` / `rt_is_some` on the
  decoded integer. A stored `3` equals `RT_NIL`, so it read as None.
- `.unwrap()` called `rt_unwrap_or_self` and then decoded the
  already-decoded integer again with `rt_value_as_int_wide`, so
  `4 >> 3 == 0`.

`lookup_builtin_tag` (`src/compiler/70.backend/backend/interpreter_calls.spl`)
stores `print` as 3 and `println` as 4 and reads them with
`get` / `is_none` / `unwrap`. Under gdb on the P4 binary,
`rt_dict_get("print")` returned `0x18` (a hit, tagged 3), and the word passed
to `rt_is_none` was `0x3`. The Phase 3b compiler emits the same sequence. It is
the bootstrap CLI and has no `run` command, so the bug never showed there.

## Fix

When the receiver carries a presence bit:

- `.is_some()` returns the bit, and `.is_none()` returns its negation.
- `.unwrap()` on an integer payload branches on the bit and returns the word unchanged, with no
  second decode. The result is not marked as a runtime value.

Other payloads keep their existing recovery path; `.?` may re-box an erased int.
