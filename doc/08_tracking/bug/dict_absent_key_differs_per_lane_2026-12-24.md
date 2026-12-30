# An absent dictionary key gives a different answer on every lane (decision 32)

**Status:** OPEN (P2)
**Date:** 2026-12-24

`d[k]`, a store, `get`, `contains`, `contains_key`, `has`, `in`, `remove` and a literal, with a key of type `K?` that is
absent. Today a text, integer or enum key is taken as an ordinary key by native code; a struct key stops since
389f28db8da. The tree has met the danger already: `visited[nil] = true` did not store, `visited.has(nil)` stayed false
and the loop hung (`src/compiler/80.driver/driver_build/parallel.spl:300`).

## Rule

An absent key has no entry. Where the static type of the key is `K?`, type inference refuses the program; the ways out
are `if val k = key:`, `key ?? default` and `key.unwrap()`. Where the type is not known at compile time (an erased
`dict`, a bare `T`, unsafe code), every operation stops with "dictionary key is absent". Never a key equal to nil, never
"not found". `Dict<K?, V>` is refused at its declaration. A struct or tuple key with an optional field stays legal. For a
key of static type `K` no check is emitted.

## Steps

| Step | What | State |
|---|---|---|
| 1 | Type inference: warning `W-DICT-OPTIONAL-KEY`, counted over the built code by the next Phase 3 compiler (frozen directories counted, not edited, a list for the owner); then the error | warning written, not counted |
| 2a | Native: the stop at run time for text, integer and enum keys of static type `K?`, and for a struct key the same text | done (Wave 5F-1, `src/compiler/50.mir/**`, `test/01_unit/compiler/mir/dict_absent_key_native_spec.spl`) |
| 2b | Native: the stop for a key whose static type is unknown (a type parameter, `any`), rule 3 of the decision | done (Wave 5F-1, `src/compiler/50.mir/**`, `test/01_unit/compiler/mir/dict_absent_key_native_spec.spl`) |
| 3 | HIR interpreter: the same stop and text | done (`ad0b322c1c`) |
| 4 | Seed, interpreter and JIT: the same stop and text | open (lane A) |

One program is the oracle of steps 2 to 4: five key types (text, integer, enum, struct, class) times read, `contains`,
`in`, `remove`, store, `+=` and literal.

## Step 1

`report_optional_dict_key`, `report_optional_key` and `report_optional_key_declaration` in
`src/compiler/30.types/type_infer/inference_expr.spl`. The kind stands in brackets: `index`, `first key` (the store that
gives `var m = {}` its key type), `method <name>` (`in` arrives as `contains`), `literal`, `declaration`. After an
`index` inference goes on with the unwrapped key; before, the mismatch ended the inference of the function, so later
places were not seen. The right side of `and` and `or` is checked with what the left side proves about the key, and `k == None`, `k != None` count as a guard like `is_none()` and `is_some()` (review 104). `simple check` and the Deny profile keep an `index` as an error, as the mismatch was.

`if k != nil:` is no guard: `None == nil` is false in compiled code, and narrowing does not take it for one.

Not seen: a key whose type inference does not know (step 2b), and the parameter types of a lambda.

The warnings of the default gate were collected in `ctx.warnings` and never printed; they go to standard error now, and
with them `[W-TYPE-ARRAY-ELEM]`, the mixed-sign warning and `SPL-PAT-001`. For each module and rule at most 10 places
are printed, then one line with the full number:

    [typecheck-count] W-DICT-OPTIONAL-KEY count=<number> module=<module>

`SIMPLE_MIR_VERIFY_WARNING_CAP=100000`, the limit of `W-RECORD-ALIAS`, prints every place here too. To count a build:

- The compiler that does the building must contain the warning. A Phase 3 built by an older compiler reports nothing; the
  number comes from the next build that this Phase 3 compiler does.
- Use a new `SIMPLE_CACHE_SCOPE`: a warm build restores finished artifacts and checks nothing, and a module loaded as an
  interface only is not checked. No line at all is not a zero.
- `SIMPLE_BOOTSTRAP=1` does not hide the lines, and a worker process writes them to the same log (built twice, 2026-12-24).
- A module can be checked by more than one worker, so add up unique lines:
  `grep -a '^\[typecheck-count\] W-DICT-OPTIONAL-KEY count=' log | sort -u | sed 's/.*count=//; s/ .*//' | awk '{ n += $1 } END { print n }'`

Known false warning: after `if k == None: return` with an `elif` that goes on, two arms go on, and what only the first
condition proved is not kept for the lines after the `if`. Write the return as an `if` of its own.

## Step 2b: what native lowering does not know

Step 2a emits the check from the static type `K?` of the key. Two kinds of key have none:

- **A type parameter `T`.** A generic function has one compiled body, and a key of type `T` is a bare word in it. An
  absent value is the word 3, which is also the integer 3, so a test on the word would stop correct programs. The body
  would have to know if `T` is an optional type for this call. The type argument is known only at the call: either type
  inference refuses a call that binds an optional type to a `T` used as a dictionary key (rule 4 of the decision,
  `Dict<K?, V>`, seen through the call), or the call gets its own copy of the body, in which the key is a `K?` and step
  2a applies. A generic function called from another module and a method of a generic class need the same.
- **`any` and an erased `dict`.** The word can be a tagged value, where absent is exact, or a raw one, where it is not.
  Lowering would have to record for each such local which of the two it holds; where it is tagged, the check of step 2a
  is right as it stands.

Until 2b is done such a key is still taken for an ordinary key by native code. The row must not be closed before.

- Reproducer: `test/01_unit/compiler/type_infer/dict_optional_key_spec.spl`
