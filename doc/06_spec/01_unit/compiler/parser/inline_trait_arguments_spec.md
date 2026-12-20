# Inline trait argument transport

Run `bin/simple test test/01_unit/compiler/parser/inline_trait_arguments_spec.spl --mode=interpreter`.

For REQ-GENERIC-BOUND-TRANSPORT, inspect the flat parser rows for function
headers. The argument list must survive adjacent closing brackets. Commas
and equality inside a bound stay within it. A following trait or default
occupies a separate entry. An unclosed list and a parameterized extern
constraint must report errors.

The flat representation preserves associated equality for later stages.
The type bridge still rejects unsupported equality constraints.

Enums and type aliases use the shared zero-argument parser and retain bare bounds.
