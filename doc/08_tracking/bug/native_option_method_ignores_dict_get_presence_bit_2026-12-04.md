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

- String interpolation (`"{x}"`) rendered the raw word, so an absent value
  printed as `3`. Fixed 2026-12-05; see the follow-up below.
- `for v in x` over an optional: FIXED 2026-12-05 (see below).
- A float payload whose bits equal 3 is not covered. Only integer words take
  these paths.
- An argument to a generic-class method (`Bx<i64?>.put(hit)`): FIXED
  2026-12-05 (see below). `b.put(5)` (a plain literal into a `T = i64?` slot)
  is still passed raw; that is the class-erased raw-slot ABI, not a
  presence word, and is not changed here.

Spec: `test/01_unit/compiler/50.mir/presence_word_consumers_spec.spl` has 18
cases. Most check both a `val` and a `var` binding.
- Base: 5/18 pass. The 5 are guards for paths that were already correct
  (3 already-covered consumers, 2 binder cases).
- This fix: 18/18. All checks are
MIR-shape checks on the seed (diagnostic). There is no native execution of a
stored-3 case yet.

## Follow-up (2026-12-05): string interpolation of an Optional

Symptom: `"{x}"` with `x = d.get(k)` over `Dict<text, i64>` printed the
decoded word, so an absent key printed `3`, the same as a stored 3. A typed
`i64?` (a parameter, a call result or a `Some(3)` literal) used the `(bool, T)`
tuple render, which reads a one-word handle as two fields.

Format. This follows existing convention; it is not new:
- `src/runtime/runtime_native.c` `rt_opt_value_to_string` and its Rust twin
  `io_print.rs` cite an owner rule of 2026-11-06: `Option::Some(v)` /
  `Option::None`.
- The seed interpreter prints `p=Option::Some(3) q=Option::None` and, for a
  text payload, `t=Option::Some(hi)`.
- `doc/07_guide/compiler/seed_jit_f64_option_some_print_sink_reverification.md`
  shows interpolated `Option::Some(0.1)` for an `f64?`.
- `test/01_unit/compiler/jit_erased_option_text_form_spec.spl` expects the same
  form. It is tagged in-development, so it states intent and is not a
  passing pin.

Where the sources disagreed:
- The pure-Simple interpreter's `value_to_string` had no `Value.Option` arm
  and printed `<option>`. It now prints the form above.
- For `d.get(k)`, the seed interpreter prints the bare value (`x=3`, absent
  `nil`). `jit_parity/primitive_method_parity_spec.spl` records that
  divergence. This change renders `Option::Some(3)` / `Option::None` there
  too, which is an OWNER DECISION to confirm.

Fix (`render_optional_interp_operand`, `expr_dispatch.spl`). It applies only
when the operand's HIR type is `Optional`:
- Integer payload (a `d.get` presence word, a `var` holding one, or an
  `i64?` handle):
  - Presence comes from the bit. If there is no bit, it comes from
    `rt_is_none`.
  - The payload comes from `option_scalar_payload_of`: the word itself, or
    the handle after `rt_unwrap_or_self`.
  - The `interp_opt_some` arm renders `Option::Some(` + `rt_raw_i64_to_string`
    (or `_u64_`) + `)`. The `interp_opt_none` arm renders `Option::None`.
  - A scalar handle stores its payload RAW, so `rt_opt_value_to_string` on the
    unwrapped word would print a present 3 as `Option::None`. That function
    is therefore not used for integer payloads.
- Decoded text word: the same presence branch, wrapping the word itself.
- Boxed text handle: `rt_unwrap_or_self` then `rt_opt_value_to_string`. A
  text payload is never the nil word.
- `if val` binders (payload-typed), `x ?? 0` and non-Optional operands keep
  their old lowering.

Still open:
- `bool?`, `f64?`, `char?` and struct or enum payloads keep the old lowering:
  the tuple render, or the raw word. The f64 form needs
  `rt_opt_f64_value_to_string`.
- The self-hosted Cranelift k1 JIT lane and the baremetal runtime list bind
  neither `rt_unwrap_or_self` nor `rt_enum_new`, so Optionals do not run there
  yet. The k1 probe failed with E-JIT-RUNTIME-EXTERN-UNBOUND (`rt_enum_new`).
  `rt_opt_value_to_string` is defined in both the C and the Rust runtime.

Spec: `test/01_unit/compiler/50.mir/optional_interpolation_render_spec.spl`,
16 cases: 5/16 pass on base (the unchanged-path guards and the
already-correct text binder), 16/16 with this fix. Two older specs assumed the old lowering and were updated:
- `if_val_payload_interp_type_spec.spl`: a plain `T?` local now tests
  presence with `rt_is_none` and has no tuple render.
- `string_temp_drop_spec.spl`: `rt_opt_value_to_string` returns a fresh
  string, so it is a temporary producer.

`numeric_interpolation_abi_spec.spl` fails 3/6 on base and with this change
alike. Evidence is MIR-shape checks on the seed (diagnostic). Nothing
executes natively.

## Follow-up (2026-12-05): owner decision, `d.get(k)` renders bare

Owner decision on PR #14444: in string interpolation, a `d.get(k)` result
prints its bare value. `"x={d.get(k)}"` prints `x=3`, or `x=nil` when the key
is missing. This matches the seed and
`jit_parity/primitive_method_parity_spec.spl:87`. Every other Optional keeps
`Option::Some(v)` / `Option::None`.

- Native: `render_option_by_presence` gains a `bare` mode for every
  presence word, meaning an int `d.get` word or a decoded text `d.get` word,
  whether held in a `val`, a `var` or written inline.
  - When the key is present it prints the payload alone. The payload is still
    copied into a fresh string, so freeing the result never frees the stored
    dict value.
  - When the key is absent it prints `nil`.
  - Typed `i64?` / `text?` handles keep the Option form.
- An inline `.ok` / `.err` also carries a presence bit, so it renders bare
  too. The owner decision does not cover that case. Confirm it if it matters.
- Pure-Simple interpreter: it cannot match. Its `Dict.get` returns the same
  `Value.Option` as `Some(..)`, so `value_to_string` cannot tell a `d.get`
  result apart once the value is bound. It keeps the Option form, and its
  `d.get` interpolation therefore differs from the native lane and the seed.
  Matching would require `Dict.get` in the interpreter to return the flat
  value, which changes every `d.get` consumer there.

Spec: `optional_interpolation_render_spec.spl` has 17 cases, including a new
inline `d.get(k)` case. On the previous head 13/17 pass: the four `d.get` bare
cases fail. With this change 17/17 pass. `if_val_payload_interp_type_spec`
is 4/4 and `string_temp_drop_spec` is 12/12. These are seed MIR-shape checks
and are diagnostic only.

## Follow-up (2026-12-05): owner decision, every Optional bare; `{x:?}` debug form

Second owner ruling, which supersedes the `d.get`-only rule above:
`"{x}"` prints EVERY Optional bare. That covers `d.get(k)`, `.ok()` /
`.err()` and typed `T?` such as `val v: i64? = Some(3)`. A present value
prints its payload and an absent one prints `nil`. The new debug form
`"{x:?}"` prints `Option::Some(v)` / `Option::None`. A non-Optional prints
the same under both forms.

- Parser: `parse_interpolation_fragment_formatted_at`
  (`10.frontend/core/string_interpolation_expand.spl`) first parses a region
  as written. Only when that fails, and the trimmed region ends in `:?` with
  a non-empty operand not ending in `:`, does it reparse the operand.
  `flat_bridge_build_string_regions` sets `Interpolation.has_format = true,
  format = "?"`. The core `expand_string_interpolations` path promotes to
  `EXPR_INTERPOLATED_STRING`, and its bridge arm re-derives the flags from
  the verbatim region text (`interpolation_region_debug_flags`). Other
  format specs (`{x:.2}`) stay literal text with W-STR-BRACE-001. The
  bootstrap HIR path (`module_declarations_bootstrap.spl`) still hard-codes
  `has_format: false`.
- Native: `lower_string_interpolation` passes `debug` into
  `render_optional_interp_operand`, and every int/text arm uses
  `bare = not debug`. The boxed `text?` handle now decides presence with
  `rt_is_none` FIRST and renders the `rt_unwrap_or_self` payload. It no
  longer calls `rt_opt_value_to_string`, which inferred absence from the
  payload word.
- Pure-Simple interpreter: `eval_interpolated_string` uses
  `interp_value_to_string(value, debug)`. `value_to_string` and its other
  callers are unchanged. `Result.ok()` / `.err()` were unresolved methods
  there; they now return `Value.Option`.
- Native `bool?` / `f64?` handles: PR #14607. Follow-up (TODO 889, 2026-12-06):
  - struct / class Optionals (`Pt?`, `Bx?`, `d.get(k)` over structs) SIGSEGVed
    when absent and printed `(false, )` when present. Their MIR type is the
    `(bool, T)` tuple, so `coerce_concat_operand` read fields off the Option
    word. They now branch on `rt_is_none` and render the interpreter's label
    (`<Pt>` / `<object>`) without reading the payload. A plain struct `{p}`
    printed empty and now prints `<Pt>`, also matching the interpreter.
  - a `d.get(k)` word over bool is the flat tagged 11 / 19 / 3 word, so a
    present false printed 19. It is now read in place (`rt_is_none`,
    `rt_unwrap_or_self`, the 1/11 true decode), allocating no handle.
  - `.ok()` / `.err()` over `Result<bool>` / `Result<f64>` arrive as handles
    and were already fixed by #14607; specs now pin it.
  - an `f32?` handle stores f64 bits. It rendered through the f64 renderer,
    so `Some(0.1)` printed `0.10000000149011612` natively, the same gap as a
    plain native f32 `{x}`. Closed 2026-12-07 (work/889-f32-shortest-print):
    plain f32 `{x}`, `print`, `.to_text()` and the `f32?` Some arm call the
    new `rt_raw_f32_to_string(double)` (C `runtime_native.c` + Rust twin in
    `io_print.rs`), which narrows to `float` and prints the fewest digits
    (1..9) that `strtof` round-trips, laid out like the f64 renderer: fixed
    point, never scientific, `.0` on integral values (`0.1`, `1.5`,
    `340282350000000000000000000000000000000.0` for FLT_MAX,
    `0.000000000000000000000000000000000000000000001` for 1e-45, `-0.0`;
    NaN/inf delegate to `rt_raw_f64_to_string`). Evidence: MIR-shape spec
    `optional_interpolation_render_spec` (4 new cases red -> green) plus a
    clang harness over the C function (fixed cases + strtof round-trip over a
    stride of every finite float). Not executed end to end natively: the
    deployed `bin/simple` is the Rust seed, which does not run this lowering.
  - the interpreter prints `<Name>` for a struct even when it defines
    `to_string()`, and a generic struct by its bare name (`<Gb>`); native
    now matches both.
- Still open: a `d.get(k)` over f64 is decoded to an F64 before any presence
  test (`rt_value_as_float`, excluded from `dict_get_preserve_flat_nil`), so
  its miss is lost at the producer and interpolation keeps the old lowering.
  Fixing it needs a presence bit on F64 dict reads, which changes `== nil`,
  `??` and `if val` for every f64 dict read. Enum payloads also keep the old
  lowering. The Rust seed literalizes `{x:?}` (W-STR-BRACE-001) and
  still prints a typed `T?` in the Option form. The seed-lane specs
  (`jit_erased_option_text_form_spec`, `f64_option_some_print_sink_spec`,
  the `t_parse_int` row of `primitive_method_parity_spec`) pin that seed
  output and are unchanged.

Specs: `optional_interpolation_render_spec.spl`,
`frontend/interp_debug_format_spec.spl` and
`test/feature/usage/string_interpolation_optional_debug_spec.spl`.
Before the change, with the new specs: the parser spec passed 0/3 and the
MIR/interpreter spec passed 15/34. After it they pass 3/3 and 34/34, and the
feature spec passes 6/6. `if_val_payload_interp_type_spec` is 4/4.
`interp_brace_literal_fragment` is 3/3, `interp_fragment_span` 3/3 and
`placeholder_lambda_interpolated_arg` 13/13. `flat_bridge_string_scan_spec`
is 7/8, and the same with the base `convert_nodes.spl`, so that failure
predates this change. The runs used the Rust seed, so the evidence is
diagnostic only.

## 2026-12-05 — `for v in opt` and generic-class `T` arguments

Causes:
- `for v in opt` had no Optional arm. `lower_for` sent every non-range
  iterable to `lower_for_iterator`, which emits the #143 error for anything
  that is not an array/text. An `i64?` param arrived as MIR `Tuple`, a
  `d.get(k)` word as `I64`; both errored.
- A generic-class method's bare `T` slot is masked to `Error` by
  `mask_class_erased_raw_param_types_v1`, so `lower_method_call_arg` keeps
  the argument raw, and `adapt_class_erased_raw_operands_v1` only boxed nil
  and text. A presence word went through as its decoded payload.

Fixes:
- `lower_for` now detects a scalar Optional iterable
  (`for_optional_scalar_payload_v1`: a local's own HIR type, the expression
  type, or an inline `d.get(k)` on a declared `Dict<K, V>`). It lowers the
  iterable as the parser's `if val` desugar (`val v = opt.?` + `v != nil`)
  and branches into a one-shot loop frame (`for_opt_body` / `for_opt_exit`),
  so `break` / `continue` leave it. The body is lowered directly, not through
  `lower_if`. `lower_if` returns the unit join slot, so freeing its result
  would target the wrong local. Lowering the body directly lets the
  discarded body tail go through `maybe_free_discarded_block_value_v1`, as
  in `lower_while`. A float/bool binder is decoded on the present edge, the
  same rule `lower_if` uses. HIR `for` now types the binder by the payload
  and stamps an untyped call iterable with its settled `T?` type.
- `adapt_class_erased_raw_operands_v1` builds the Option handle
  (`presence_optional_value_handle`) only when the receiver instantiates
  that `T` as Optional (`class_erased_slot_is_optional_v1`).
  - Review fix: an ungated first version handed `Bx<i64>.put(hit)`, after a
    nil check, an Option handle in a raw i64 slot.
  - The receiver's DECLARED symbol type is read first. For
    `var b: Bx<i64?> = Bx(v: nil)`, the local carries the constructor's
    inferred `Bx` with no type arguments, and only the annotation names
    `i64?`.
  - Unknown type arguments and static calls keep the raw word, as on base.
  - `if val` binders and `i64?` params are unchanged.

Spec: `test/01_unit/compiler/50.mir/optional_for_and_generic_class_arg_spec.spl`
(12 cases).
- The for-loop cases cover `i64?`, `f64?` and `bool?` params, a call, a
  `val`/`var` presence word, and an inline `d.get(k)`. Each checks that
  `for v in X` makes exactly the calls `if val v = X` makes, with the same
  presence test blocks and one `for_opt_body` / `for_opt_exit`.
- The generic-arg cases cover `Bx<i64?>` (local and param receiver) and the
  `Bx<i64>` negatives (local and param, after `if hit != nil`).

Results:
- Base: 7 of 9 original cases failed.
- Ungated version: 10/11. The new `Bx<i64>` negative was red.
- Final: 12/12.
- 21 related 50.mir specs give identical verdicts before and after. The 3
  pre-existing failures (`dotq_bool_slot_presence`,
  `for_in_runtime_tuple_decode`, `try_struct_payload_field_for_in`) fail on
  the same cases.

All checks are MIR shapes on the seed (DIAGNOSTIC). There is no native run of
a stored-3 loop yet.

## Follow-up (2026-12-07): `d.get(k)` over f64 returns a real Option handle

Owner decision 2026-12-07 (TODO 889 leftover). A `d.get(k)` over
`Dict<_, f64>` decoded the hit with `rt_value_as_float` and handed every
consumer the double. A float has no spare bits for absence, so the miss was
lost at the decode. `== nil`, `??`, `if val`, `.is_some()` and `{x}` then
called `rt_is_none` / `rt_is_some` / `rt_unwrap_or_self` on the double, and a
returned `d.get(k)` was the bare double. The owner ruled out a presence-bit
side channel and a NaN sentinel.

Fix: `dict_get_f64_option_handle` (`expr_dispatch.spl`), taken by
`lower_dict_runtime_read` for `as_option` with an F64 value type.
- Miss (`raw == RT_NIL`): the bare nil word 3. No allocation.
- Hit: decode the float on that edge only, then
  `emit_option_handle_with_disc(.., 0)` (`rt_enum_new(1, Some, bits)`, bitcast
  payload). One small allocation per hit, accepted by the owner.
- The merged i64 result is registered like any `f64?` handle
  (`option_value_locals`, runtime value, HIR `f64?`), so every consumer takes
  its existing `f64?` handle lowering.

Ownership: no emitted MIR releases a scalar Option handle. `Some(x)` and
`ensure_option_handle` handles are not released either
(`emit_wrapped_release_v1` covers fresh wrapped struct/array call results
only). So nothing can release this handle twice, and the hit handle is
unreleased, exactly like every other `f64?` Some. That cost is tracked by
`seed_typed_f64_option_some_heap_allocates_per_some_never_released_2026-11-27`.

Spec: `test/01_unit/compiler/50.mir/dict_get_f64_option_handle_spec.spl`
(15 cases). Base: 10 red, 5 green. Fix: 15/15.
- Handle built on the hit edge only, decode on that edge, none on the miss
  edge. Consumers read the handle: `== nil`, `?? 0.0`, `if val`,
  `.is_some()`, a returned `d.get(k)`, `{x}` (bare: the float or `nil`) and
  `{x:?}` (`Option::Some(..)` / `Option::None`).
- After the handle, the callee sequence equals the same code over an `f64?`
  parameter for a narrowed `x + 1.0`, `d.get(k) == 1.5` and
  `var x = d.get(k); x = 2.0`.
- Guards: `d[k]` over f64 and `d.get(k)` over i64 / text / bool / struct
  build no handle.
- Probed on the side, all identical to the `f64?` parameter control:
  `.unwrap()`, `.unwrap_or()`, `match`, an `f64?` argument, a narrowed `f64`
  argument and return, `val y: f64 = x`, `xs.push(d.get(k))` and
  `for v in d.get(k)`.

`optional_interpolation_render_spec`: the case that pinned the old f64
lowering now expects the handle render (62/62). Related 50.mir and dict specs
give the same verdicts as base (`float_text_option_lowering_spec` fails the
same 2 cases on base).

~~Still open: `d.get(k)` over **f32** decodes the hit and loses the miss in the
same way (this fix is F64 only).~~ Closed by the follow-up below. All evidence
is MIR shape on the seed; there is no native run on a self-hosted binary.

## Follow-up 2026-12-07: f32 `d.get(k)` and enum Optionals (branch work/889-f32-dget-enum)

**f32.** `lower_dict_runtime_read` now sends `as_option` + F32 as well as F64
to `dict_get_f64_option_handle`. The hit edge decodes the F32 and
`emit_option_handle_with_disc` widens it before the bitcast, so the handle
holds f64 bits like every `f32?` handle (#14619 / #15028 convention). The
result is typed `f32?` (from the declared value type, or `Float(32)` from the
MIR type when none reached here), so `{x}` takes the `is_f32` arm and renders
through `rt_raw_f32_to_string` (payload kind 5), never the f64 renderer.

**Enum payloads.** Probed before the fix (MIR shape on the seed, and the
pure-Simple HIR interpreter executed):

| case | native before | interpreter |
|---|---|---|
| `c: Color?`, `{c}` / `{c:?}` | `(bool, T)` tuple render: `(`, `, `, `)` + `rt_raw_bool_to_string` over the Option word, no presence branch | `<Color>` / `nil`, `Option::Some(<Color>)` / `Option::None` |
| `s: Shape?` (payload variant) | same tuple render | `<Shape>`, `Option::Some(<Shape>)` |
| `{d.get(k)}` over `Dict<_, Color>` | `rt_raw_i64_to_string` over the raw word (the pointer, or 3 on a miss) | label / `nil` |
| plain `p: Color`, `{p}` | raw handle into `rt_strcat_tagged` (empty) | `<Color>` |

The interpreter's `value_to_string` renders `Value.Enum(t, ..)` as
`<{type_name}>` = `<Color>` for every variant, the same shape as `<Pt>` for a
struct. So this is the struct/class lowering gap, and it takes the same fix:
`nominal_interp_label` returns `<ShortName>` for a user enum (symbol kind 3),
and the existing nominal arm branches on `rt_is_none` without reading the
payload. `rt_is_none` is safe on an enum handle: it is true only for the nil
word or an Option-tagged (`enum_id` 1) handle, so a user enum handle is
present and the `d.get(k)` miss word 3 is absent. Unit-only enums are
`rt_enum_new` handles too (probe: `Some(Color.Green)` emits two
`rt_enum_new`), so no fieldless variant is a flat word that could equal 3.
Built-in `Result` / `Option` never reach the label: they are not `Named`
enum types in HIR. A name exclusion was tried and removed as dead code
(deleting it left every case green); a plain `{r}` over `Result<i64, text>`
keeps its previous callee sequence, and `Option<i64>` / `Result<..>?` render
no label (pinned).

Specs (red -> green):
- `dict_get_f64_option_handle_spec`: 11 new f32 cases, base 10 red (the
  `d[k]` guard was green), fix 26/26. Includes `same_as_param_control`
  against an `f32?` parameter for `x + 1.0`, `== 1.5`, `?? 0.0` and
  reassignment.
- `optional_interpolation_render_spec`: 9 new native enum cases (6 red on
  base; the 3 Result / Option guards green) and 2 interpreter cases pinning
  `<Color> <Color> nil Option::Some(<Color>) Option::None <Shape> Option::Some(<Shape>)`
  and the f32 `d.get` text `0.1 nil Option::Some(0.1) Option::None`; fix 73/73.
- Same pass/fail counts as base: `mir_lowering_silent_fallback_spec` (8/12),
  `native_optional_payload_extraction_class_spec` (0/5),
  `jit_erased_option_text_form_spec` (0/4) (counts compared, not case names);
  `infer_type_lowering_diagnostic_spec`, `hir_expr_to_mir_coverage_spec` green.

**Owner question (not blocking).** The Rust seed prints a plain enum as
`Color::Red` (variant name kept) and a `Some(enum)` as `<enum@0x..>`; the
pure-Simple interpreter and now native print `<Color>`, which drops the
variant. Whether `{c}` should name the variant in all lanes is a separate
decision; this change only makes native match the pure-Simple interpreter.


## Follow-up 2026-12-07: enums print their variant (owner decision; branch work/enum-interp-variant-name)

**Owner decision 2026-12-07** (answers the owner question above): interpolating
or `to_text` of an enum value prints the VARIANT in every lane, the seed's text:
`"{c}"` with `c = Color.Red` -> `Color::Red`; payload variants
`Shape::Circle(2.0)`, `Fig::Box(3, 4)`, `Fig::Tag(ab)` (text bare),
`Fig::Wrap(Color::Green)` (nested). Optionals: `{x}` -> `Color::Red` / `nil`,
`{x:?}` -> `Option::Some(Color::Red)` / `Option::None`. Struct `<Name>` and
class `<object>` are unchanged (also as an enum payload: `Hold::Pin(<Pt>)`).

**Seed reference, measured on `bin/simple` (Rust seed) this day:**

| lane | `Rect(3, 4)` | `Circle(2.0)` | `Some(Color.Red)` `{o}` | `c.to_text()` |
|---|---|---|---|---|
| seed default (JIT) | `Shape::Rect(3, 4)` | `Shape::Circle(576460752303423488)` | `<enum@0x..>` | `Color::Red` |
| seed `SIMPLE_EXECUTION_MODE=interpreter` | `Shape::Rect((3, 4))` | `Shape::Circle(2.0)` | `Option::Some(Color::Red)` | `Red` |

Named slots print positionally in both (`Shape::Pt(1, 2)`). The adopted text
is `Enum::Variant(a, b)` (the JIT lane's separators and the owner's float
example); the seed's `((3, 4))`, raw f64 bits, `<enum@0x..>` and bare `Red`
are seed defects, recorded in TODO 1007 and not copied.

**Pure-Simple interpreter.** `value_to_string` gains a `Value.Enum` arm
(`interpreter_calls.spl`): short type name (after the last `.`), `::`,
variant, and when there is a payload `(slot, slot)` with each slot through
`value_to_string` (tuple values in order, struct-payload fields in their
construction order). `.to_text()` / `.to_string()` on an enum with no own
method (it used to fail "unresolved method call: to_text") now returns the
same text (`interpreter_control.spl`, after the user-method lookup).

**Native.** No variant name was reachable at runtime: the C runtime has
`rt_enum_register_name` + `rt_core_format_enum` (seed codegen registers
`Enum::Variant` at each construction), but no pure-Simple lowering calls it,
and its payload render is untyped `rt_to_string` (wrong for raw scalar
words). So the render is built in MIR from static facts instead, with no new
runtime symbol: `render_enum_interp_text` (`expr_dispatch.spl`) reads
`rt_enum_discriminant`, branches over the enum's `enum_variant_index(_q)` /
`enum_variant_discriminants(_q)` (the tables `rt_enum_new` used), and each
`interp_enum_variant` block emits a constant `Enum::Variant(` segment plus
its payload slots decoded by DECLARED type exactly like a match binding
(one slot `rt_enum_payload` + `decode_declared_enum_payload_slot`; 2+ slots
`rt_tuple_get` + `decode_enum_tuple_payload_slot_v1`), rendered by
`rt_raw_{i64,u64,f64,f32,bool}_to_string`, text copied, nested enums
recursively (depth 3, then `<Name>`), struct/class as their label. An
unknown discriminant falls back to the old `<Enum>`. Wired into the plain
interpolation arm, the Optional arm (payload kind 6: `rt_unwrap_or_self`
then the render; it unwraps only an Option-tagged handle), and enum
`.to_text()` / `.to_string()` (`method_calls_literals.spl`).

Only the key the variant table came from is used for payload types, and a
contested bare name (`enum_bare_ambiguous`) keeps the `<Name>` label: the
bare maps are last-wins across modules.

Trap: a unit variant may be registered as an empty TUPLE (`Dot` had kind
"tuple", 0 types), so "no slot types" is treated as unit.

Specs (red -> green) in `optional_interpolation_render_spec`: 6 native enum
cases rewritten from `<Color>` to variant renders plus 2 new (payload types:
f64, `Box(i64, i64)` via 2 `rt_tuple_get`, text, nested `Color`, bool; enum
`.to_text()`), 1 interpreter case rewritten and 3 new (payload shapes,
named-slot `Fig.Box(w: 3, h: 4)` -> `Fig::Box(3, 4)`,
`.to_text()`). Base: 9 red of 75 (+2 red when the `.to_text()` cases were
added); fix 78/78 on the rebased head (with the uncommitted
`sffi_env_get` stub: the deployed seed lacks #15089, 60 of 78 fail
`sffi_env_get not found` without it). `dict_get_f64_option_handle_spec` 26/26,
`interpreter_backend_spec` 13/13, `wa_src_lane9_riscv64_guards_spec` 7/7,
`hir_expr_to_mir_coverage_spec` 6/6; same counts as recorded base:
`mir_lowering_silent_fallback_spec` 8/12, `native_optional_payload_extraction_class_spec` 0/5.
Evidence is MIR shape + the pure-Simple interpreter on the seed; native e2e
still awaits a self-hosted binary (P4 row 882).

**Shared render function per enum (2026-12-07, branch work/enum-render-shared-fn).**
The per-site inline branches are gone. `render_enum_interp_text` now emits ONE
call to `__enum_to_text_<Enum>_<hash16>` (`fn(enum handle) -> text`, the hash
over `current_module_id` + the variant-table key, so two modules or two
same-named enums never collide), emitted once per module by
`enum_render_function_v1` with the old body (`emit_enum_render_body_v1`). It
is published through `native_trait_thunks` (lambda lifts copy that list in and
back, both publish lanes emit it). A placeholder is pushed before the body is
lowered, so a recursive enum (`Tree::Node(l: Tree, r: Tree)`) calls itself:
the depth-3 cap is gone. The body is lowered on a fresh `MirBuilder` with
every `reset_function_local_tracking` table saved, reset and restored (LocalIds
restart at 0; a leaked `fresh_text_temps[n]` would free a caller temp).
Nested enum slots call the nested enum's function. Payload slots now follow
the interpreter's `value_to_string` (payloads never render bare): char via
`rt_char_from_code`, Optional as `Option::Some(v)` / `Option::None` (the
`{x:?}` render), `[i64]` / `[text]` via `rt_to_string` (`[1, 2]`, unquoted),
tuple / dict as the interpreter's constant `<tuple>` / `<dict>` (pinned by an
interpreter spec; the C `rt_to_string` would print `(a, b)` / `{k: v}`, so it
is deliberately not used). `print c` / `println` / `eprint` of a user enum
(`lower_bootstrap_print_call`) now calls the same function instead of the
numeric arm, and frees the text after printing.
Specs: `optional_interpolation_render_spec` 84/84 (was 78; 13 red before the
fix: 8 existing enum cases rewritten to inspect the helper, 5 new — one helper
for 4 sites in 2 functions, recursive enum, lambda lift, `print c`,
char/Optional/array/tuple/dict slots — plus 1 interpreter pin), seed with the
uncommitted `sffi_env_get` stub.

**Remaining (TODO 1007).** A generic `T` payload slot still renders `<?>`
(the function is per enum, not per instantiation; the site's type args are
not threaded in). Arrays of any element type other than `i64` / `text` render
`<?>` (`rt_to_string` element text not proven equal to the interpreter's for
floats / enums / nested arrays). A variant whose payload types are not
retained renders its bare name. The interpreter prints struct-payload slots
in construction order (named construction in declaration order is pinned).
Seed defects above. Native e2e still awaits a self-hosted binary (P4 row 882).
