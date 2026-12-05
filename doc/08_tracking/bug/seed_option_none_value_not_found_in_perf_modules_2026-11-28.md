# Seed: bare `Option.None` value fails inside perf semantics modules (2026-11-28)

On seeds `simple-local-20261128f` and `...g` (interpreter), evaluating the value
expression `Option.None` inside `resource_contract_verifier_v1.spl`
(`cost_expr_const_value_v1`, any non-constant operand) and
`complexity_baseline_diff_v1.spl` (`_cbd_find_entry`, a function with no matching
entry) raises `semantic: class `Option` not found in this scope`. The same
expression works in a spec file, and `Option.Some(...)` and `case Option.None:`
patterns work in these modules.

Workaround applied (behaviour preserving): the six value sites now use `None`
(`resource_contract_verifier_v1.spl` lines 163, 169, 176, 189, 193 in constant folding; `complexity_baseline_diff_v1.spl`
`_cbd_find_entry` line 795). Root cause (module scope resolution of `Option` for the bare
variant value) is a seed defect, not fixed here.

Unreachable guard resolved: `parse_baseline_json_v1` `tokens.len() == 0` was
removed (the first token read already reports unexpected-eof). The
`out.len() > 16384` bound in `_cbd_json_read_entries_array` is kept as an
independent bound; 13-key entries make more than 16384 exceed 1 MiB first.
