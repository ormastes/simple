# Native: `match` on an optional enum value takes the wrong branch

- **Status:** open (P1); the compiler lane confirmed it as a compiler fault and has not taken the fix
- **Found:** 2026-12-22, bridge lane, in the first run of `src/app/ui.electron/app.spl` as a native program
- **Toolchain:** released rc.71, `native-build --entry-closure --backend llvm --target x86_64-pc-windows-gnu --mode one-binary`

## Symptom

A value of type `Ev?` is matched against the patterns of `Ev`. No pattern of the enum is ever taken: the match goes to
`_`, or, without `_`, ends the program with `total enum match fell through on 'UIEvent'`. The same happens when the
optional value is passed to a parameter declared as `Ev`. The compiler accepts both without a message, also after
`.is_some()`.

## Repro

```simple
# Smallest repro: an optional enum matched directly against the enum's patterns.
enum Ev:
    Quit
    Key(name: text)
    Size(w: i32, h: i32)

fn poll(which: i64) -> Ev?:
    if which == 0:
        return nil
    if which == 1:
        return Ev.Key(name: "q")
    if which == 2:
        return Ev.Size(w: 3, h: 4)
    Ev.Quit

fn name_of(event: Ev) -> text:
    match event:
        Ev.Quit: return "quit"
        Ev.Key(name): return "key {name}"
        Ev.Size(w, h): return "size {w}x{h}"
        _: return "OTHER BRANCH"

fn direct(which: i64) -> text:
    val event = poll(which)
    match event:
        Ev.Quit: return "quit"
        Ev.Key(name): return "key {name}"
        Ev.Size(w, h): return "size {w}x{h}"
        _: return "OTHER BRANCH"

fn passed(which: i64) -> text:
    val event = poll(which)
    if event.is_some():
        return name_of(event)
    "nil"

fn unwrapped(which: i64) -> text:
    val event: Ev = poll(which) ?? Ev.Quit
    name_of(event)

fn bound(which: i64) -> text:
    if val Some(event) = poll(which):
        return name_of(event)
    "nil"

fn inferred(which: i64) -> text:
    val event = poll(which)
    if event.is_some():
        val inner = event ?? Ev.Quit
        return name_of(inner)
    "nil"

fn main() -> i64:
    var which = 1
    while which <= 3:
        print "{which} direct:    {direct(which)}"
        print "{which} passed:    {passed(which)}"
        print "{which} ??:        {unwrapped(which)}"
        print "{which} if val:    {bound(which)}"
        print "{which} ?? infer:  {inferred(which)}"
        which = which + 1
    return 0
```

Result, the same for a variant without payload, with one text and with two `i32`:

| Form | Result |
|---|---|
| `match event:` on the optional value | OTHER BRANCH (wrong) |
| optional value passed to a parameter of type `Ev`, after `.is_some()` | OTHER BRANCH (wrong) |
| `poll() ?? Ev.Quit` | right |
| `if val Some(event) = poll():` | right |

Built and run in 3 minutes under 2 GB, without any import and without local patches. Not tested: the interpreter, the
cranelift backend, optional structs, the pattern `Some(Ev.Key(name))`.

## Where to look

Named by the compiler lane from reading, not proven: `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`, the
owner lookup for enum matches (about line 4070 to 4150) and the "fell through" message (line 6830). Whether the current
`release/1.0.0` still has the fault is unknown: only the rc.71 binary was run. The expected behaviour is in
`test/01_unit/compiler/interpreter/option_enum_match_variant_spec.spl`.

## Earlier records

- `match_on_optional_enum_variant_falls_to_wildcard_2026-08-07` (closed as fixed): the same symptom for `match`, then
  measured as wrong in the interpreter and right in the JIT. The fix there, in the seed, makes the pattern look through
  the optional value. The native program of rc.71 is wrong, so the fault is not gone on this path.
- `option_binding_passed_to_nonoptional_param_accepted_2026-12-13` (verification pending): an unguarded `T?` for a `T` is to
  be rejected, a guarded one is accepted. The call in the repro is guarded by `.is_some()`, so it is accepted on purpose
  and the native program has to unwrap the value there. The compiler lane reads that record more strictly (reject it), so
  code should not rely on this form.

## To close

The match looks through the optional value and a guarded value is unwrapped when it is passed on, also natively. The
repro above, as a native test, has to print the right name in every line.

Places in the tree that use the wrong forms: `ui_hosts_use_optional_event_unwrapped_2026_12_22.md`.
