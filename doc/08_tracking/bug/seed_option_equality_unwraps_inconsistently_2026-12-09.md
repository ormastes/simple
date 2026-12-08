# Seed: Option equality silently unwraps, and inconsistently (2026-12-09)

- **Severity:** P2
- **Status:** open
- **Component:** Rust seed interpreter, Option comparisons and the `to_equal` matcher
- **Found by:** Fable review of the #15613 stale-reader follow-up (branch `work/15613-stale-readers-20261209`)

## Summary

On the Rust seed (`bin/local/simple`, 55214880 bytes, 2026-12-07), comparing an
Optional to a bare value is accepted: the seed unwraps `Some(v)` for some types
and not for others. The `to_equal` matcher and the `==` operator also disagree
about `text`. No doc or owner decision allows this implicit unwrap, and it hides
stale readers: after #15613 changed `NLLError.primary_span`, `TypeInfo.bits`/`signed`
and `CompileError.location` to Optional, specs that compared them to bare values
kept passing on the seed.

## Measured (Fable probes `probe.spl`, `eq_spec.spl`)

| Expression | Seed result |
|---|---|
| `Some(3) == 3` | true |
| `Some(false) == false` | true |
| `Some("abc") == "abc"` | **false** |
| `expect(Some("abc")).to_equal("abc")` | **passes** |
| `expect(Some("7:3-8")).to_equal("zzz")` | fails (`expected Option::Some(7:3-8) to equal zzz`) |
| `Some(3) < 4` | type error |

So `==` unwraps `i64` and `bool` but not `text`, the matcher unwraps `text`,
and ordering comparisons do not unwrap at all.

## Expected

One rule. Comparing `T?` with `T` should be a type error (or always false), as
with ordering. Presence is checked with `.is_some()` / `.is_none()` / `if val`,
and the value with `?? default` or after unwrapping.

## Workaround in tree

The #15613 follow-up converted the known sites to `x ?? -1` / `x ?? ""` /
`x ?? false`, so they no longer depend on this leniency:
`ownership_flow_spec`, `nogc_assignment_policy_spec`,
`test/fixtures/compiler/nogc_nll_flow_probe.spl`, `vhdl_backend_spec`,
`compiler_sffi_top_level_json_field_spec`, `compiler_sffi_wire_serialization_spec`.

## Fix scope

Seed only; not fixed in the follow-up. A fix will turn red any remaining spec that
compares an Optional with a bare value. Those are real stale readers.
