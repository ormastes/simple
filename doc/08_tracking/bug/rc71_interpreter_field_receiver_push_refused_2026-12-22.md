# rc.71 interpreter refuses a mutating method on a field receiver

- Status: fix-implemented-verification-pending (source on release/1.0.0 carries the change; no binary built from it was run for this record)
- Severity: P2
- Observed: 2026-12-22 on rc.71 `simple.exe run`, Windows x86_64 (sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older)
- Separate from `interpreter_index_store_leaves_unknown_value_rc71_2026-12-13`: the failing program below has no index store.

## Symptom

```
class B:
    parts: [text]
    me add(s: text):
        self.parts.push(s)
fn main():
    var b = B(parts: [])
    b.add("one")
```

stops with `mutating method on a non-variable receiver`. So do a push on a
struct field from `main`, and `self.parts = self.parts.push(s)`.
`StringBuilder.push` (`src/lib/common/string_builder.spl:10`) has the same
shape, `me.parts.push(s)`; the theme gallery's legacy CSS path stopped there.

## Cause

At 8d226d6a95bd, `write_back` (`interpreter_control.spl:459-468`) accepts only
`NamedVar` and `Var` receivers. A `Field` receiver leaves `name` empty and is refused.

## Workaround on rc.71

Copy to a local, push, store back. Measured: two pushes give length 2 and the right text.

```
var p = self.parts
p.push(s)
self.parts = p
```

## State on release/1.0.0

`write_back_place` in the same file sends `Field` and `Index` receivers to
`store_place`. Existing cover: `interpreter_push_value_semantics_spec.spl`,
"writes me-method array field pushes back without mutating struct alias".
Not run here. Pushing onto a call result (`mk().push(x)`) also fails on rc.71;
its behaviour on the current source was not checked.
