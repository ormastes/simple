# `var b = a` for a Dict copies on the interpreter and aliases in native code

**Status:** OPEN (P2)
**Found:** 2026-12-24, review 82 of `work/rel100-f32-literal-c21f` (programs in `fx82/` of the review)

## What happens

`var b = a` for a Dict followed by a store into `b`: the interpreter leaves `a` unchanged (a copy), native code changes `a` too (an alias). Found by review 82. Same on the base. Related, not repaired here: the session working on record copies (130327) has the same topic for records.

## Repair

Not done.
