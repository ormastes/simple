# A generic class's `T` field is a raw word, and generic code takes it for a tagged one

**Status:** OPEN (P1)
**Date:** 2026-12-23

A generic class keeps a bare `T` field as a raw word and its methods take and return raw words. A free generic function and an operator inside a method cannot know the type of a raw word. The program is `test/fixtures/repro/rel100_value_gaps/generic_class_field_in_generic_code.spl`, run on the HIR interpreter and as LLVM IR linked against the C runtime (`irprobe.sh <file> 14`), on release source and the same with the generic struct fix.

| answer | program | native | right |
|---|---|---|---|
| 7 | `fn first<T>(b: Box<T>) -> T: b.v` with `Box(v: 1.5)` | 0 | 150 (as `x * 100`) |
| 8 | `fn wrap<T>(v: T) -> Box<T>: Box(v: v)`, then `wrap(5).get() + wrap(5).v` | 45 | 10 |
| 9 | `wrap(1.5).get()` | an address | 150 |
| 12 | `fn twice() -> T: self.v + self.v` on `Box(v: 1.5)` | 9223372036854775807 | 300 |

The other ten answers are right. With `struct` in place of `class` all fourteen are right since `native_generic_struct_getter_int_field_zero_2026-12-23`: a generic struct keeps the tagged word in the field.

## Not fixed

Two ways out: give generic classes the tagged field of generic structs (it changes the raw-word method ABI in about twenty places of `50.mir`), or refuse a bare `T` field read, a constructor and an operator on a raw `T` in generic code with a compile error. A text scan of `src/compiler`, `src/lib`, `src/app` and `src/os` finds 13 generic classes and 16 generic structs with a bare `T` field, 28 field reads of such a field in free generic functions (iterator, persistent sorted map) and 2 constructors there, so the error would refuse code that builds today.
