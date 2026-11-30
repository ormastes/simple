# Seed interpreter: `continue` inside a `val x = match ...` arm is not honoured (2026-11-29)

Status: open (seed). Found while writing `data_schema_resolver_mcdc_spec`.

## Symptom
In `src/compiler/00.common/data/data_schema_resolver.spl` (`data_schema_decls_from_sdn_v1`):

```
val tree = match data_sdn_text_field_v1(node, "tree"):
    case Ok(t): t
    case Err(m):
        diags.push(data_invalid_v1(decl_key, node_at, m))
        continue
if tree.len() == 0 or ...
```

For a declaration whose `tree` (or `view`) is a number, the `Err` arm runs, `diags.push` runs, but the
`continue` does not leave the loop body: `tree` is bound to nil and the next line fails with
`method len not found on type nil`, instead of the intended diagnostic "'tree' must be text".

## Reproduce
Seed `simple-local-20261128f.exe`, SDN
`data_policy:\n  declarations:\n    d:\n      tree: 3\n      view: "t.V"\n`
through `data_schema_decls_from_sdn_v1(source, "x.sdn", "o")`. The same crash for `view: 3`.

## Expected
Control flow statements (`continue`, `break`, `return`) inside a match arm used as the initializer of a
`val` must transfer control exactly as in statement position. (`return` inside such arms works, e.g.
`val rules = match ...: case Err(d): return Err(...)`.)

## Impact
The two refusals are not asserted in `data_schema_resolver_mcdc_spec`; coverage of those lines needs the
seed fix or a source rewrite of the call site (a plain `match` statement setting a `var`).
