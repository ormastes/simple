# Shared layout attributes

## Overview

The parser and HIR share the representation of layout attributes before type checking.

## Operator workflow

Run the spec in interpreter mode from the repository root. Both examples should pass.
The first constructs C and packed attributes and checks their layout kind and flags.
The second supplies the same default platform twice and checks that validation
returns exactly one DuplicateDefault diagnostic.

## Evidence limits

These examples exercise attribute construction and platform variant validation.
Target-specific sizes and alignments are computed separately in the types layer.

[Executable specification](../../../../../test/01_unit/compiler/00.common/layout_attributes_spec.spl)
