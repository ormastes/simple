# A loop variable named `fn` is accepted, and every use of it is read as a lambda

Status: VERIFICATION PENDING. Found on 2026-12-23 by the census of colon-block writes
(linux_aarch64). Repaired in the self-hosted parser (`parse_for_binding_name` in
`src/compiler/10.frontend/core/parser_stmts.spl` rejects keyword `fn`).

```simple
class N:
    n: i64
fn main() -> i64:
    var s = 0
    for fn in [N(n: 3)]:
        s = s + fn.n
    s
```

| Lane | Result |
|---|---|
| seed `471f3e4839dc` | 3 |
| self-hosted HIR, run on the seed | `unresolved name: n` at 6:20 |
| the same with `for fn in [1, 2]: s = s + fn` | no HIR error, then `invalid operands for +` |

Either the binding must be refused with a message that names the keyword, or the
name must work. `test/01_unit/compiler/frontend/unit_identifier_expression_statement_spec.spl:126`
uses it; its loop variable is renamed in the change that files this record.
