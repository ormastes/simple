# An optional value goes into a plain place without a report

Status: VERIFICATION_PENDING (P1). Decision 34 of 2026-12-24: `T?` is not `T`. A value declared optional is opened where it is used as a
plain one (`if val`, `??`, `.unwrap()`, a presence guard); everything else is an error.

## What the self-hosted checker does (46 small programs, both profiles, 2026-12-24)

| place | default build before | now |
|---|---|---|
| `return o`, tail `o` | error | error |
| `n = o`, `p.x = o`, `xs[i] = o`, `d[k] = o` | error `E-OPTION-UNGUARDED-ASSIGN` | same |
| `xs.push(o)`, number or text | `[W-TYPE-ARRAY-ELEM] (element)` | same |
| `xs.push(s)`, a record | silent | `[W-OPTION-INTO-PLAIN] (element)` |
| `val n: i64 = o`, also at module level | silent | `(binding)` |
| `P(x: o)` | silent | `(field)` |
| `[o]`, `{"a": o}`, a tuple | silent | `(element)` |
| `f(o)` | silent (`E-OPTION-ARG` under a stricter profile) | `(argument)` |
| `obj.m(o)` | silent in every profile | `(method argument)` |
| `return if c: o else: 3`, `val n: i64 = if c: o else: 3` | silent | `(branch)` |

A place whose site is not known has the word `(value)`. The errors of the strict profile did not change.

Not reported, on purpose: the direct result of `pop` / `first` / `last` / `get` of a container, also through a local
without a written type (decision 21 owns it), and a local that a guard narrowed (`.is_some()`, `.is_none()`, `.?`). A
`var`, a field and an index are never narrowed, so a guarded one is reported.

## Counting

The same line and the same rules as for `W-DICT-OPTIONAL-KEY` (`dict_absent_key_differs_per_lane_2026-12-24.md`): the
compiler that builds must contain the warning, a new `SIMPLE_CACHE_SCOPE`, unique lines only.

    grep -a '^\[typecheck-count\] W-OPTION-INTO-PLAIN count=' log | sort -u | sed 's/.*count=//; s/ .*//' | awk '{ n += $1 } END { print n }'

The warning looks only at a value that inference has just typed, and leaves at once if that type is not optional. A
mismatch ends the check of its function, and so does the constructor of an imported record: it is `undefined` for type
inference, which a default build does not say. Places after it are not counted.

**A count without `SIMPLE_OPTION_CENSUS=1` is incomplete:** the two-module bootstrap build of
`test/fixtures/compiler/option_into_plain/main.spl` found 1 of 4 places without it and all 4 with it (2026-12-24).

`SIMPLE_OPTION_CENSUS=1` counts those too: the rest of such a function is read for these two warnings, imported
constructors, module constants and the branches of a mismatching `if` or `match` included. Every other finding there is
dropped, so no build gets a new error. Type inference then takes about 1.65 times as long (6491 CPU ticks against 3900 for 8 compiler files), so it is off by default; without it
no cost was measurable (7705 against 7879). Use a new `SIMPLE_CACHE_SCOPE`.

Also with it the number is a lower bound. Not seen: a positional value in a constructor of an imported type (the order of its fields is
not known), an argument of a method of an imported type or a named one (no signature here), the default value of a field,
a value whose type inference does not know, and the second and later such branch of one `if` or `match`.

## Steps

1. Count, repair the places, then the error. **Implemented on 2026-12-26 (Lane C46-OPT, `dc5880b9fa`)**: Phase 3b `stage3-b.log` census found 5 sites across 3 files (`expression_components.spl:823` diverging `?? return None` false positive, `driver_aot_native_output.spl:1871` unannotated copy of narrowed optional false positive, and 3 `rt_tuple_get` sites in `module_callable_types.spl`). All 5 are fixed, default-build coverage gaps (module constants, disagreeing `if`/`match` branches, imported record named fields, multi-entry `DictLit`, `ArrayRepeat`, named method arguments) are closed, and `[W-OPTION-INTO-PLAIN]` is promoted to `error[E1003] [E-OPTION-INTO-PLAIN]` in default builds, Advisory/Warn/Deny typecheck, and `simple check` (with a `SIMPLE_BOOTSTRAP=1` counted-warning fallback until full Stage-2/P4 bootstrap confirms zero closure hits).
2. A guarded value that is handed on must arrive opened, in the native lanes and both interpreters. Pending P4 verification.
3. Seed: bindings, fields, elements and scalar assignment. Pending seed parity.
