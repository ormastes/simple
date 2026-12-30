# Seed interpreter: `xs[true] = v` stores at index 1

**Status:** open. **Severity:** P2. **Date:** 2026-12-24

An array store with a bool index is a compile error in the seed's lowering ("must be an integer"). `simple run` answers a
compile error with a fall back to the interpreter, and that one accepts the program. Measured: `xs[true] = 9` on an array
starting with 1 prints `1 9`.

By reading: `Value::as_int` (`value_impl.rs:83`) turns `true` into 1, and a float into its whole part, so a float index is
probably taken as well (not measured).

## Repair (not started)

Refuse a bool, and a float, as array index in the interpreter with the message of the compiled lanes. `as_int` itself has
other callers; the check belongs where the index is read (`interpreter/node_exec.rs` for stores). Test: the four
`refused_*.spl` fixtures in interpreter mode.
