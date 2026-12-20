# Structured inline trait arguments

Run `bin/simple test test/01_unit/compiler/frontend/inline_bound_conversion_spec.spl --mode=interpreter`.

For REQ-GENERIC-BOUND-TRANSPORT, parse a function whose second parameter
has a Carrier bound with one type argument. The structured header must
retain the trait name and argument count without parser errors.
