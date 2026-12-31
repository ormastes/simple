# MIR validity verifier (`MIRV-*`) and MIR lowering advisories

## What it prevents

Invalid MIR reaching a backend, where it shows up as a crash or wrong code far
from the cause: raw text/aggregate-to-narrow-scalar casts (the "ptr to i8" LLVM
crash), call arity and argument-type disagreement, missing block targets,
duplicate `Switch` cases, unknown enum variants, out-of-layout field indexes,
duplicate symbols, unit-typed storage.

- Verifier: `src/compiler/50.mir/mir_verify.spl` — one linear pass per function.
- Rule registry: `config/compiler/mir_verify_rules.sdn`; in-binary projection
  and level resolution: `src/compiler/50.mir/mir_verify_levels.spl`.
- Driver step: `CompilerDriver.verify_lowered_mir_v1`
  (`src/compiler/80.driver/driver_pipeline_lowering.spl`), called by both
  `lower_to_mir` entry points **only when lowering succeeded**.

## How it reports

Every rule lands warn-first (`lifecycle: warning`). A finding names rule id,
module, function, block, instruction and source span:

```
MIR verify [MIRV-002]: raw cast between text and narrow scalar: opaque<str> -> u8; ... (module m, fn f, block 2, inst 7) at path.spl:16:9
```

Warnings are capped per rule per build: the first 10 lines, then one count
line. Errors are never capped. The `mir_verify` pass receipt carries the
module and diagnostic counts (`SIMPLE_PASS_RECEIPT`).

## Three lowering advisories share the switch

`E-MIR-TYPE-Error` (an unresolved `HirTypeKind.Error` type erased to `i64` in
`lower_type`) and `E-MIR-MATCH-GUARD` (guard-count invariant of enum-match
lowering) are **advisories**, not verifier rules. At the default level they are
recorded in `MirLowering.mir_advisories` — never in `MirLowering.errors`,
because non-driver routes abort on `errors.len() > 0` and array/dict literal
lowering compares `errors.len()` around each element. The driver prints them as
capped warnings and records a `mir_lowering_advisory` receipt; other routes drop
them. `E-MIR-TYPE-Error` advisories are rate-limited to 3 per module + function
plus one summary line.

`W-RECORD-ALIAS` reports two records that are one object in native code and two in
the interpreter: a binding of an array or dictionary element, or of an optional
record from any place.

```simple
val p = xs[0]
p.a = 9        # reported here: native code also changes xs[0]

val q = xs[1]
xs[1].a = 9
print q.a      # reported here: native code prints 9
```

A later release gives such a `p` its own copy. Write `xs[0].a = 9` if the element
should change, or store `p` back (`xs[0] = p`); read the element again if the new
value is wanted. `W-RECORD-ALIAS-POSSIBLE` is the second form where the element may be
another one (`xs[i - 1]` and `xs[i]`), or with a call in place of the write: a `me`
method on the container or its owner, or a `mut` parameter, of the same module. It
does not look at what the callee does. Both forms follow the order of the lines:
a write and a read in different branches are reported, and so is a write to a field
that is not read through `q`, or to `xs[i]` after `i` has changed.

Not reported: a write inside a `me` method called on `p`, in a function that takes
`p` as `mut`, or in a lambda; a read that stands before the write in a loop body;
a possible write by a method or function of another module; a place with `!` inside it
(`h.o!.items[0]`); a record bound by
`if val`, by an assignment to an existing variable, by a function that returns an
element, or by `first()` / `get()`.

The build log gets, for each module and each of the two codes, the first 10 places
(`SIMPLE_MIR_VERIFY_WARNING_CAP=100000` prints them all) and one line with the full
number, also with `SIMPLE_BOOTSTRAP=1`:
`[typecheck-count] W-RECORD-ALIAS count=<n> module=<m>` and
`[typecheck-count] W-RECORD-ALIAS-POSSIBLE count=<n> module=<m>`. To count a build,
use a new `SIMPLE_CACHE_SCOPE` (a module that is not lowered to MIR prints nothing,
so no line is not a zero), add up unique lines (`sort -u`), and match the code with
the space after it: `W-RECORD-ALIAS ` is the certain cases only.
`SIMPLE_MIR_VERIFY_LEVELS="W-RECORD-ALIAS=off"` silences it.

`E-FIELD-UNKNOWN-RECEIVER` (promoted from the former `W-FIELD-UNKNOWN-RECEIVER`
lowering advisory in decision 50) refuses a field read or write on a value whose
class or fields the compiler does not know at compile time, instead of silently
reading or writing slot 0. Declare the receiver's type.

```simple
fn second(items) -> i64:           # error E-FIELD-UNKNOWN-RECEIVER: declare receiver type
    items[0].b
fn second(items: [Rec]) -> i64:    # fine
    items[0].b
```

`W-JOIN-UNTYPED-WORD` names an integer word of unknown type beside a float in an
`if` or `match` without a declared type. It is converted as an integer, which is
wrong if the word is something else, so declare the type of the place. The robust
and critical profiles refuse it. Beside `nil` the same word is a warning, because a
present 3 is the word of nil there. Beside a float, the other profiles follow when a build of the
compiler, the library and the applications reports none.

```simple
val v = if c: xs.map(\x: x + 1)[0] else: 0.5         # warning
val v: f64 = if c: xs.map(\x: x + 1)[0] else: 0.5    # fine
```

`W-CHAR-TO-TEXT` names a `char` (`s[i]`) where a `text` is expected: an argument,
a result, a field, an element, a branch beside a text, or the receiver of a method
of `text`. It is converted as `c.to_text()` does it, for now; after phase 3 it is an
error (ADR-005, point 3). A char beside a literal of one character
(`if c: s[i] else: 'z'`) gets no warning. One warning per place, with the same cap and level switch:
`SIMPLE_MIR_VERIFY_LEVELS="W-CHAR-TO-TEXT=error"` refuses it today.

```simple
show(s[i])                  # warning
show(s[i].to_text())        # fine
s[i].trim()                 # warning
s[i].ord()                  # fine; also s.char_code_at(i), where i counts bytes
```

A `char?` is converted in a place for a `text?`. `s[i] == "7"` and `"a" + s[i]` do not warn yet.

`W-ARRAY-MIXED-LITERAL` counts array literals without a declared type whose
elements are of different kinds. A later release refuses them (decision 37):

```simple
val d = [1, "x", true]          # warning: mixes integer and text
val d: list = [1, "x", true]    # fine
```

Until then such a literal is a `list`, as in the interpreter. Not mixed: `nil`
beside a value, an integer beside a float, integers of two widths, and two
different records. A literal compared with a `list` (`d == [1, "x"]`) is a `list`
too. The same cap and level switch apply.

`E-JOIN-NON-TEXT` (promoted from the former `W-JOIN-NON-TEXT` lowering advisory
in decision 39, step c) refuses `xs.join(sep)` and `[e0, e1].join(sep)` at
compile time when the element type is known to be a number, a bool, a char or an
option. `join` takes text elements only:

```simple
val a: [i64] = [10, 11]
a.join(" ")                        # error E-JOIN-NON-TEXT: this list holds integer elements
a.map(\x: "{x}").join(" ")         # fine
```

Silent for `[text]`, and where the element type is not known (`list`, a type
parameter): there the element is tested when the program runs and stops with
"join needs text elements".

### `W-PARAM-WRITE-NO-MUT`: a write through a parameter without `mut`

Printed after HIR, not by the MIR verifier, but under the same limit. One line per
form, parameter, function, called function and place:
`src/a.spl: [W-PARAM-WRITE-NO-MUT] (push) parameter `xs` of `f` is changed without `mut`: ... (line 12, col 5)`.
Forms: `element`, `field`, `compound` (also `p += v` on a list or dictionary itself), `push`, `push_result`, `method`, `me_call`,
`pass_mut` (handed to a `mut` parameter) and `pass_on` (handed to a parameter without
`mut` that the called function writes). It fails no build. The rule is in
`doc/05_design/compiler/memory/when_a_list_or_record_is_copied.md`.

A run prints the first 10 lines over all modules, then how many are left out;
`SIMPLE_MIR_VERIFY_WARNING_CAP=<n>` raises that. For a count use `SIMPLE_HIR_CACHE=0`
and one worker: a worker knows only the functions of its own modules, and a module
loaded as an interface has no bodies to look at. Not reported: class objects, own
values (`var own = p`, loop and `if val` names, `p.unwrap()`), lambdas, writes after
`p = ...` at the outermost level, and what is not known: a field whose type is a type
parameter, a method the compiler did not resolve, a function value, a part of a
tuple (`p.0.push(1)`).

The line also says what the lanes do today. For a record parameter `mut` can change
the program: a changed field (`p.n = v`) reaches the caller in no lane without it,
while a push into a list inside the record (`p.items.push(v)`) does so in every lane.
For `clear`, `reverse`, `insert`, `fill` and `sort_by` on such a list it depends on the lane.

### `W-LIST-SUM-COPY`: a sum that copies a list in every round of a loop

Printed while a file is parsed, under the same limit, never an error; a place counts once
in a run, also where `run` parses a module twice:
`warning[W-LIST-SUM-COPY]: line 6, col 13: this sum copies the list `b` in every round of the loop; ...`.
`b = b + [v]` and `b += [v]` make a new list when somebody else may hold the old one,
for example because the loop hands `b` to a function. If nobody keeps the old list,
write `b.push(v)`.

Only for a name that is known to be a list: by its declaration (`var b: [i64] = ..`,
`var b = [1]`, a parameter `b: [i64]`) or because `[..]` is added to it. Not reported:
`b = b + other` where `b` came from a call, a field or an element without a written type
(the parser has no types); a sum outside a loop in a function that a loop calls; a sum of
which only the first round copies; `b = b + other`, even with a written type, in a file
that has neither `+ [..]` nor `+=` anywhere (the file is not looked at); a file that comes from the parse cache.

## Level switch

```
SIMPLE_MIR_VERIFY_LEVELS="MIRV-002=error,MIRV-005e=off,*=warning"
```

| level | effect |
|---|---|
| `error` | fatal; nothing is handed to a backend |
| `warning` | reported, build continues (default for every id) |
| `off` | not reported |

- `*` sets every id not named explicitly — **the `MIRV-*` rules and the two
  `E-MIR-*` lowering advisories**. `*=error` therefore turns the advisories into
  fatal lowering errors on every route (bootstrap, JIT, backend, SimpleOS tool),
  not just the driver. Name them explicitly (`*=error,E-MIR-TYPE-Error=warning`)
  to keep them advisory.
- Under `E-MIR-TYPE-Error=error` every occurrence is an error; there is no rate
  limit and no summary line.
- When every `MIRV-*` rule is `off` the verifier walk is skipped entirely
  (receipt `state=skipped`).
- The spec is resolved once per run. A malformed entry, an unknown level or an
  unknown id rejects the **whole** spec: every id keeps its registry default and
  the driver reports a build error. A typo never resolves to `off`.
- `SIMPLE_ASSURANCE_WARNING_PHASE` downgrades a verifier `error` one level. It
  does not downgrade a promoted lowering advisory.

## Adding a case

1. Add the record to `config/compiler/mir_verify_rules.sdn` and the same row to
   `mir_verify_rules()` (`mir_verify_rule_registry_spec.spl` pins the two).
2. Report it with `self.report("MIRV-xxx", ...)` in `mir_verify.spl`; build
   message text only on the failure path.
3. Add a must-fail and a must-pass example under
   `test/01_unit/compiler/50.mir/mir_verify/`.
4. A new lowering advisory uses `self.advisory(code, message, span)` and must
   be listed in `mir_lowering_advisory_ids()`.

## Known limits

- `MIRV-005e` is "no definition anywhere in the function", not dominance.
- Cross-module callees are not checked (identity is resolved at link time).
- `config/compiler/mir_verify_baseline.sdn` is a reference measurement, not an
  enforced ratchet.
- Promotion of any rule to `error` needs a full-closure zero-hit run first.
