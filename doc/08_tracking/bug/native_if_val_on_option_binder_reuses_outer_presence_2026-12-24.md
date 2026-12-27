# Native: `if val` on a binder that is itself an option takes the handle as the payload

Status: fixed (2026-12-27). Severity P2. Found 2026-12-24 by lane if-val-bool.

## Program

`test/fixtures/repro/native_nested_bool/min.spl`:

```
fn wrap(b: bool?) -> Option<bool?>:
    Some(b)
fn show(nn: Option<bool?>):
    if val inner = nn:
        if val v = inner:
            print "{v}"
        else:
            print "inner-none"
```

| call | want (seed-new interpreter) | Stage 2 native-build (LLVM) |
|---|---|---|
| `show(wrap(Some(true)))` | true | false |
| `show(wrap(Some(false)))` | false | false |
| `show(wrap(None))` | inner-none | false |
| `Option<i64?>` holding `Some(Some(7))` | 7 | 106618434581985 (a pointer) |

Stage 2 is `bin/stage2-simple`, source efde393263a, sha256 f5572d77d16b, NOT
admitted. Seed is seed-new (e468821eeb91), `SIMPLE_EXECUTION_MODE=interpret`.
No error on either side: a silent wrong value.

## What is right and what is wrong

Matrix `test/fixtures/repro/native_nested_bool/probe.spl`, native, scores for
Some(Some(true)), Some(Some(false)), None:

- wrong: `if val inner = nn` then `if val v = inner` (2 2 3, want 1 2 3); the
  same with a call as the base; the same after `val typed: bool? = inner`;
  with `nn = Some(a)` built from a local, `Some(None)` reads as a present
  false (2 2 2, want 1 2 8).
- wrong, worse: `Option<i64?>` gives the handle as the number.
- right: `match` at both levels; `if val` outside with `match` inside;
  `match` outside with `if val` inside; `is_none()` / `unwrap()` at both
  levels; `Option<text?>` (Some("yes"), Some(""), None; `Some(None)` of text
  was not tried).

So the stored value is right. Only the second `if val`, on a binder that came
from a first `if val`, reads it wrongly.

## Layer: MIR lowering (by reading, not proven by a build)

HIR is right: the first binder is typed `bool?`, which is why `match inner`
works. In `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, the
value-position `ExistsCheck` arm:

- line 12536: every `.?` result word gets
  `presence_word_locals[result_local.id] = is_some_local.id`;
- the Let copy in `mir_lowering_stmts.spl` (about 2552-2560) gives the binder
  its own copy of that bit;
- lines 12397-12403 and 12433, and `lower_cond` at
  `mir_lowering_stmts.spl:5737`: a base that carries a presence bit is taken
  as "a DECODED payload-or-nil word": the bit is the answer of the test and
  the word is the payload.

That is true when the payload is a scalar. When the payload is itself an
option (the `HirTypeKind.Optional(_)` arm at about line 12597, which marks the
word `option_value_locals`), the word is the handle of the inner option. The
second `if val` then uses the OUTER bit as the inner presence (so `Some(None)`
is present) and the handle as the payload (a pointer for `i64`; its low bit is
0, so `false` for `bool`).

Probable repair, for the owner of expr_dispatch.spl: a `.?` result whose
payload type is `Optional(_)` must not carry a presence bit as a decoded word,
or the base test must ignore the bit when the base local is in
`option_value_locals`. Not done here: the file is reserved by the sync
session, and no compiler build is allowed in this lane to test it.

The same Stage 2 was not rebuilt from the current release (84219d12c0d); the
lines above are read from that release and are still there.

## How likely in real code

- A written nested optional type (`T??`, `Option<T?>`, `Option<Option<T>>`)
  does not occur in `src/compiler`, `src/app` or `src/lib` (grep: 0 outside
  three parser comments).
- An implied one does: 134 declarations of `Dict<K, T?>` or `[T?]`. A program
  is wrong only if it opens `d.get(k)` / `xs.first()` with one `if val` and
  the result with a second `if val`. Those double openings were not counted.

## Related rows

- `native_nested_optional_f32_e_mir_type_any_2026-12-24`: nested optional
  f32 is refused; a different failure.
- `mir_if_val_bool_binder_is_presence_predicate_2026-11-06` (closed): one
  level of `if val` on `bool?`; still right here.
- `selfhosted_interp_if_val_bool_binds_presence_2026-12-24`: the interpreter
  twin, one level.
- Plain `.?` on a `bool?` outside `if val`, for Some(true), Some(false), None:
  `val p: bool = a.?` is 110 in the self-hosted interpreter, 100 in the seed
  interpreter, 101 in Stage 2 native; untyped `val p = a.?` then `if p` is
  100, 100, 111. `seed_presence_test_of_false_or_zero_in_bool_slot_2026-12-24`
  and `stage2_dotq_presence_value_is_nil_sentinel_2026-11-03` each state one
  side; no row states the three together.

## Resolution (2026-12-27, C12b-MIR + Wave 2E-1)

- Fixed by `c899b54a43` (`mir_lowering_stmts.spl` detaching the outer `presence_word_locals` bit on nested Option `if val` binders + `switch_operators_calls.spl` skipping re-wrap of `option_value_locals`) together with Wave 2E-1's `optional_inner_eq_type_v1` deferral in `expr_dispatch.spl`.
- Verified natively: `test/01_unit/compiler/mir/nested_option_if_val_native_repro_spec.spl` and `test/01_unit/compiler/mir/nested_option_if_val_native_prevention_spec.spl`.
