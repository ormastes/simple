# A generic struct built from a `T` value: the field was read as an integer

**Status:** VERIFICATION_PENDING (P1)
**Date:** 2026-12-31

```simple
struct Box<T>:
    v: T
fn rr<T>(a: T) -> T:
    val bx: Box<T> = Box(v: a)
    return bx.v
```

`rr(7.5)` printed an address-like number in native code (rc.87, Cranelift and LLVM) and 7.5 on the interpreter and the seed JIT. No error was given. f64, bool, text and lists were wrong; integers and structs were right by chance.

## Cause

- The constructor stored the word of `a` as it was, and recorded the word's own slot type `i64` as the type of the field. The read then decoded an integer. The guard of `native_generic_struct_getter_int_field_zero_2026-12-23` looks for a `T` argument on the base, which a struct built in the same body does not have. Plain code had the fault too: `Box(v: ident(x))`.
- A struct update (`Two(..t, b: 2)`) recorded `i64` for each copied field, and no struct name: `m.b.a` after `val m = Two(..n, a: 8)` gave the stored word.
- `Many(xs: [a, b])` in a generic body: the type checker stamps `[i64]` on `m.xs` of every generic function of the file.
- `var m: Many<f64> = Many(xs: [])`: only the annotation names the type, and it was not used.

## Fix

`src/compiler/50.mir`: the constructor records "a word of unknown type" and binds the parameter to the enclosing `T`; an update takes the types and struct names of its base; a stamp is not used where the field still is a `T`; the annotation gives the arguments the constructor could not.

## Test

`test/01_unit/compiler/mir/generic_struct_field_word_spec.spl` (six new cases, red before). Open until a self-hosted compiler built from this source gives 7.5.

## Not repaired

`Some(v)` of a `T` value in a `T?` field: `native_generic_optional_field_from_param_word_2026-12-31`.
