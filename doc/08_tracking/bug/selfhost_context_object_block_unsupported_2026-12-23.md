# `context <object>:` is not a self-hosted construct: the name is unresolved and the body becomes a closure

Status: open. Found on 2026-12-23 by the census of colon-block writes
(linux_aarch64).

The seed runs the body of `context obj:` in place, with `obj` as the implicit
receiver, and five specs assert that an assignment in the body reaches the
enclosing local. The self-hosted parser reads a call of a function named
`context` with a colon block.

```simple
class Calc:
    n: i64
    fn double(x: i64) -> i64:
        x * 2
fn main() -> i64:
    val calc = Calc(n: 1)
    var res = 0
    context calc:
        res = double(21)
    res
```

| Lane | Result |
|---|---|
| seed `471f3e4839dc` | 42 |
| self-hosted HIR, run on the seed | `unresolved name: context`, `unresolved name: double` |

The captured-write check warns about these bodies as well
(`W-CAPTURED-WRITE`, "inside a colon block"). The warning is wrong here: the
construct is not a closure. **Before that warning becomes an error, the parser
must know this construct**, or the check must leave it out. Sites:
`test/01_unit/compiler/interpreter/call_arg_semantics_spec.spl:65`,
`class_instance_context_method_missing_prevention_spec.spl:46,47,60,61`, and
`classes_spec.spl` and `structs_spec.spl` in `test/feature/usage` and
`test/03_system/feature/usage`. They were not migrated: a class object would
remove what they test.
