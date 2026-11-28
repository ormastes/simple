# Seed: bare `Option.None` value fails inside perf semantics modules (2026-11-28)

On seeds `simple-local-20261128f` and `...g` (interpreter), evaluating the value
expression `Option.None` inside `resource_contract_verifier_v1.spl`
(`cost_expr_const_value_v1`, any non-constant operand) and
`complexity_baseline_diff_v1.spl` (`_cbd_find_entry`, a function with no matching
entry) raises `semantic: class `Option` not found in this scope`. The same
expression works in a spec file, and `Option.Some(...)` and `case Option.None:`
patterns work in these modules.

Workaround applied (behaviour preserving): the five value sites now use `None`
(`resource_contract_verifier_v1.spl` constant folding, `complexity_baseline_diff_v1.spl`
`_cbd_find_entry`). Root cause (module scope resolution of `Option` for the bare
variant value) is a seed defect, not fixed here.

Unreachable guards found while specifying these modules (no change made):
- `complexity_baseline_diff_v1.spl` `parse_baseline_json_v1`: `tokens.len() == 0`
  after a non-blank input cannot occur (the tokenizer emits INVALID tokens).
- `_cbd_json_read_entries_array`: `out.len() > 16384` cannot be reached because
  16385 entries exceed the 1 MiB size limit that is checked first.
