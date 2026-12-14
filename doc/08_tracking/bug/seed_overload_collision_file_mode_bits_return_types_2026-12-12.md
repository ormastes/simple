# seed binds the wrong one of two same-named file_mode_bits functions that differ only in return type

Status: FIXED (P3)
Date: 2026-12-12

## Symptom

`io.file_ops.file_mode_bits` (returned `Option<i64>`) and
`file_system.metadata.file_mode_bits` (returns `i64`) were compiled together
under one public name. Container view_share could bind the Option one and fail
with `cannot convert enum Option::Some to int`.

## Workaround

The Option variant was renamed to `file_mode_bits_opt` (commit "fix(io): give
the Option-returning file_mode_bits its own name"). The seed previously had no
diagnostic or import-respecting resolution for this collision.

## Acceptance

A two-module reproducer keeps both names identical and the seed calls the
explicitly imported one, or rejects the ambiguity. See the regression tests below.

## 2026-12-13 Flattened import admission

A caller selecting only the integer provider resolved it correctly with
either import order in focused interpreter probes. Explicitly importing
both providers into the same scope produced an Option-to-integer error
in one order and silently selected the integer function in the other.
The flattened module loader now rejects this return-only collision before
interpreter or JIT dispatch. Distinct aliases and distinct parameter types
remain valid. The cached loader plus extracted validation passed both
regression groups in `src/compiler_rust/compiler/tests/return_only_imports.rs`.
The unflattened interpreter path still needs equivalent handling.

## Direct interpreter resolution on 2026-12-13

Each entry and imported module now tracks its explicit function selections
under the local name. Two concrete functions with identical parameter types
and different declared results produce an ambiguity diagnostic before a
call. A module can select distinct aliases without confusing its own
selections with transitive definitions. The earlier library rename stays
in place for compatibility.

The direct compiler library reproduced the conversion error and now rejects
both import orders at entry and nested module scope. Tests also cover an
alias collision, disjoint input types and distinct nested aliases. See
`src/compiler_rust/compiler/tests/return_only_imports.rs` and the unit and
system specs named `return_only_imports_spec.spl`.
