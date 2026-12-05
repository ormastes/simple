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

## Follow-up (2026-12-05): consumer audit

The earlier fixes covered the Option methods, `var` bindings, `ensure_option_handle`
and `match`. This pass checked every other consumer of an int presence word.
Each consumer was lowered for a `val`, a `var`, an inline `.ok`, and a control
that uses an `i64?` parameter.

Broken on base, fixed here:

| Consumer | Base | Fix |
|---|---|---|
| array literal, `push` (both forms), index store, dict value, generic `T` argument | the decoded word was stored as if it were a runtime value (it is marked as one) | `box_runtime_value` boxes the handle |
| tuple literal element | raw word stored | `presence_word_as_option_handle` |
| closure capture | raw word captured; the lifted body expects a handle | `presence_word_as_option_handle` |
| inline `.ok` in a container | boxed as a plain int (`rt_value_int_wide`), not as an Option | `box_runtime_value` boxes the handle |
| `x == 3`, `x != 3` | `rt_is_some(word)` | bit and word, no runtime call |
| `x == Some(3)`, `x == d.get(k2)` | `rt_is_none(word)` | the presence side reads its bit (`scalar_optional_is_none_v1`) |
| `.?` as a value or a condition, and a bare `if x:` | `rt_is_some(word)` | the bit |
| narrowed `x + 1` and `g(x)` into an `i64` param | `rt_unwrap_or_self(word)` | the word is the payload (`rt_unwrap_or_trap` still goes through the handle) |

The value-keeping sites go through `presence_optional_value_handle`. It boxes
only while the word is still typed `i64?`. The `if val` / `while val` binder
also carries a bit, but it is typed by its payload and is present on that
edge, so it stays the plain int. A first ungated version boxed the binder in
`xs.push(v)`, `[v]`, `(v, 1)` and a capture of `v`. That changed every
`if val v = d.get(k): xs.push(v)` in the compiler, even for an `i64?` param
source. Two spec cases now guard against it: they are red on that version and
green on base and on this fix.

Already correct, now guarded by spec cases:
- typed `i64?` arguments;
- struct and class constructor fields and field stores;
- return, `if val`, `match`, `!= nil` and `??`.

Not fixed, recorded:

- String interpolation (`"{x}"`) renders the raw word, so an absent value
  prints as `3`. There is no defined native rendering of an Optional:
  - an `i64?` param renders as a bool/int pair;
  - boxing the word would print a handle address;
  - the seed interpreter prints `Option::Some(<enum@..>)` even for an
    absent key.

  This needs a rendering decision first.
- `for v in x` over an optional does not lower, even for an `i64?` param.
- A float payload whose bits equal 3 is not covered. Only integer words take
  these paths.
- An argument to a generic-class method (`Bx<i64?>.put(hit)`) is still the raw
  word, while an `i64?` local passes its handle. These arguments do not go
  through `lower_method_call_arg`'s typed paths; `b.put(5)` is passed unboxed
  too. Not traced further.

Spec: `test/01_unit/compiler/50.mir/presence_word_consumers_spec.spl` has 18
cases. Most check both a `val` and a `var` binding.
- Base: 5/18 pass. The 5 are guards for paths that were already correct
  (3 already-covered consumers, 2 binder cases).
- This fix: 18/18. All checks are
MIR-shape checks on the seed (diagnostic). There is no native execution of a
stored-3 case yet.
