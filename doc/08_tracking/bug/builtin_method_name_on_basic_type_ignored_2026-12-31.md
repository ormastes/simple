# A user's method with a built-in's name on a basic type is ignored without a message

Status: open 2026-12-31. The rule is a language question for the owner; nothing is built before the answer.
Severity: P2. No program found is affected today (see below).

    trait Wave:
        fn cosh() -> i64

    impl Wave for f64:
        fn cosh() -> i64:
            7

    fn main():
        val v: f64 = 0.0
        print("{v.cosh()}")

This prints 1.0, the built-in `cosh`. The program compiles without a warning and its own
method is never called.

## Two faults

1. The user's method loses to the built-in and nothing says so.
2. The type checker (`infer_method_call`, `30.types/type_infer`) gives a method call on a
   number an open type that fits anything (read, not run). So `fn give() -> text: v.sin()`
   is accepted although the call gives an f64. Native code then fails in clang or prints
   the number bits as text. This is a fault under either rule below.

## Which method runs

(m) = measured 2026-12-31; the other cells are from reading the source.

| Receiver | Native before #22591 | Native, release | Seed interpreter | Compiler's own interpreter |
|---|---|---|---|---|
| text `len`, `trim` | not checked | built-in | built-in | built-in |
| array `map` | not checked | built-in | built-in | built-in |
| i64 `abs` | built-in | built-in | built-in | built-in |
| f64 `abs`, `sqrt` | built-in | built-in | built-in | built-in |
| f64 `cosh` | user's | built-in (m) | built-in (m) | built-in (m) |
| f64 `sin` | user's | built-in (m) | built-in (m) | built-in |

#22591 made the remaining math methods of a decimal number built-in in native code, so
`sin` and `cosh` now behave as `abs` and `sqrt` did before.

`hash` is an exception: the seed's compiled code calls the user's `impl Hash`
(`primitive_receiver_trait_impl_dispatch_2026-08-07.md`). Native code uses the built-in
`hash` for text.

## What is written down

No guide or spec found states the rule. The owner decided on 2026-11-29 that declaring a
type with the name of a built-in type is a compile error
(`builtin_type_name_shadowing_is_an_undecided_language_question_2026-08-22.md`); methods
were not part of that. Three Rust tests of the seed (`text_rfind_uses_string_method_lowering`,
`uppercase_string_is_empty_uses_string_method_lowering`,
`text_rfind_does_not_resolve_to_trait_default`) declare `impl text: fn replace` or
`impl String: fn trim` and expect the program to compile.

## Rust

An inherent method wins over a trait method of the same name, so `v.sin()` on an f64 is
always the standard one. A trait implementation with that name is allowed and is reached
through a generic bound, a trait object or `Wave::sin(&v)`. An inherent `impl f64` outside
the standard library is a compile error.

## Options

(a) The user's method wins. Every built-in path of native code, the seed and the compiler's
own interpreter must first look for a user's method. An implementation that forwards,
`impl HasLen for text: fn len(): self.len()`, would call itself without end. High risk.

(b) The built-in wins, as in Rust, and the clash is reported (proposed). An inherent method
with a built-in's name is an error; a trait method is a warning that a direct call uses the
built-in, while generic and trait object calls reach the trait's method. `hash` stays an
exception. It needs one table of names shared by both front ends, a check in each, and new
method names in the three seed tests. Roughly 200 lines, estimated. Low to medium risk: the
table must match what the engines provide.

With either: give the built-in methods of a number their result type in the type checker.

## Who is affected

No program in `src`, `examples` or `test` was found that declares one of the f64 math names
on f64 or f32, except the seed's old `lib/std/src/core/primitives_numeric.spl`, which no
code found uses. The main branches of the 10 split repositories cloned on the PC used have
no `impl` on a basic type at all.
