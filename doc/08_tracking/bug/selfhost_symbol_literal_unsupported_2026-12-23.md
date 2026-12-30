# A symbol literal such as `:ok` is an unresolved name in the self-hosted compiler

Status: open. Found on 2026-12-23 by the census of colon-block writes
(linux_aarch64).

```simple
fn main() -> i64:
    val status = :ok
    var result = 0
    if status is :ok:
        result = 1
    result
```

| Lane | Result |
|---|---|
| seed `471f3e4839dc` | 1 |
| self-hosted HIR, run on the seed | `unresolved name: ok` at 2:19 and 4:19 |

The body of the `if` is read as the colon block of a call, so the captured-write
check also warns about `result = 1`. Specs that need the literal:
`symbols_atoms_spec.spl` in `test/feature/usage` and `test/03_system/feature/usage`
(7 warnings each).
