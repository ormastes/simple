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

## Follow-up (2026-12-05): `var` bindings

The first fix copied the bit only onto `val` bindings. A `var x = d.get(k)`
dropped it, so `x.is_none()`, `x.is_some()`, `x == nil` and `x ?? d` called
`rt_is_none` / `rt_is_some` on the decoded word (a stored 3 read as None), and
`x.unwrap()` decoded the word a second time. Reassigning `x = 5` stored an
`rt_enum_new` handle into a slot whose earlier readers expected a decoded
word.

Fix (`mir_lowering_stmts.spl`):

- The Let copy path gives each presence-word binding its own bool slot, set
  from the initializer's bit. A `val y = x` snapshots the bit and does not
  alias `x`'s slot.
- `assign_presence_word_var` handles every plain write to such a `var` and
  writes both the word and the slot:
  - from another presence word: copies the word and the bit;
  - `nil`: writes 3 and `false`;
  - a provably scalar value: writes the raw word and `true`;
  - any other optional: classifies it once at the write.
- The slot is an ordinary mutable local, so loop back-edges and `if` merges
  read the current value's presence.

- Consumers that ignore the bit get the handle it describes,
  `presence_word_as_option_handle`: `bit ? Some(word) : nil`. Wired at:
  - `ensure_option_handle` (return, argument, Optional binding or store);
  - the flat enum-match scrutinee;
  - every Option method except `is_some`/`is_none`/`unwrap`.

  Without this, a `var` reassigned `5` and then returned, matched or
  `unwrap_or`-ed would have lost the handle it used to hold. A returned or
  annotated `d.get` word was already misread (runtime classifier plus a
  second decode); this fixes that too.

Spec: `test/01_unit/compiler/50.mir/dict_get_option_method_presence_spec.spl`
has 17 new cases, 19 in total:
- `var` × `is_none`/`unwrap`, `is_some`, `== nil` and `??`;
- reassignment from `d.get`, from an int, from `nil` and from an unknown optional;
- a loop body, one `if` arm, and a `val` snapshot;
- return, match and `unwrap_or` after `x = 5`;
- a returned `val`, an annotated `val`, and a bit-less `var` assigned `d.get`.

All checks are MIR-shape checks on the seed (diagnostic). There is no native
execution of a stored-3 case yet.
