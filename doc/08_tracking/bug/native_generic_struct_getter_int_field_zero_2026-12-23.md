# A bare `T` field of a generic struct: raw word stored, tagged word read

**Status:** VERIFICATION PENDING (P1)
**Date:** 2026-12-23

```simple
struct Box<T>:
    v: T

impl<T> Box<T>:
    fn get() -> T:
        self.v
```

`Box(v: 5).get()` printed 0 in native code (`test/fixtures/repro/rel100_value_gaps/generic_struct_getter.spl`: rc.78 Cranelift `get=0 sum=0`, seed JIT and rc.78 `run` `get=5 sum=12`).

## Cause

A generic struct has one erased body per method, and generic functions read a `T` field as a `T`, which is a tagged word. Three places disagreed with that:

- A constructor with a concrete value stored the raw word. The getter returned it and the caller decoded 5 as a tagged word.
- A read or a write through a known instance (`bx.v`, `bx.v = 7`, `bx.v += 1`) used the instance's raw type, so it was wrong for a struct built in generic code (`wrap(a).v`).
- A struct literal recorded the struct name of its argument for the field of the *declaration*. One `Box(v: P(..))` in a module made every `Box` method copy the field as a `P`, which crashed `Box(v: 5).get()`.

## Fix

`src/compiler/50.mir`: a bare `T` field of a generic struct always holds the tagged word.

- Constructor (`switch_operators_calls.spl`): a concrete value is boxed (`tag_param_field_value_v1`); the instance still records the value's own type.
- Field read (`expr_dispatch.spl`): a read through a known scalar instance loads the word and decodes it to the instance's type. A struct value is its pointer in either form and is left alone.
- Field write (`mir_lowering_stmts.spl`): the stored value is boxed; a compound assignment decodes the current word first, or combines at run time when the right side is a `T`.
- The struct-level field name table no longer takes a name from one instance's argument for a bare `T` field.

Generic classes are not changed: they keep their raw-word method ABI (`is_class_erased_container_owner_v1`).

## Results

Programs run on the HIR interpreter and as LLVM IR linked against a C runtime archive built from release source (`irprobe.sh`). Native answers, release source first:

| program | before | after | right |
|---|---|---|---|
| getter, setter: i64, u64, f64, bool, text, nested struct (11 answers) | crash on the first answer | all right | `5 13 150 10 3 255 14 500 57 12 -5` |
| copy, `Pair<A, B>`, holder, array, free generic functions, methods (14) | 4 right | all right | `59 5150 1505 37 12 57 5 150 10 150 10 10 300 4611686018427387904` |
| typed parameter, direct write, nesting, `==`, enum, 3 fields, `match` (13) | 10 right | all right | `10 300 250 808 500 10 10 2 30200 30053 6 10 -10` |

## Cost

An `f64` stored in a bare `T` field is now a heap box, one allocation for each store. Before, the bits were stored raw and a generic reader took them for a tagged word.

## Not fixed

- Generic classes: `native_generic_class_field_raw_word_in_generic_code_2026-12-23`.
- The HIR interpreter types the result of a generic method as unknown: `(Box(v: a).get() >> 60u64)` for a `u64` of 2^63 or more gives -3, and 13 once the result is bound to a `u64` local.
- A field read off a base whose instance is not known in a function without that type parameter keeps the tagged word; an integer use of it without a typed binding was not found wrong in the cases above but is not ruled out.

## Verification

- `test/01_unit/compiler/mir/generic_struct_field_word_spec.spl` on the Rust seed running `src/compiler` as source: 0 of 6 pass without the fix, 6 of 6 with it (integer fields; the C entry stands in for the runtime).
- The three probe rows above for f64, text and struct fields.
- Pending: the reproducer on a self-hosted compiler built from this source prints `get=5 sum=12` with `compile --backend=cranelift` and `native-build --backend llvm`.

## Exact commands

From the worktree root, with rc.78 `simple-runtime` (sha256 737153014fed) at `/home/yoon/.cache/simple-rc78/x/bin/simple-runtime`:

```sh
S=/home/yoon/.cache/simple-rc78/x/bin/simple-runtime
SIMPLE_LIB=src SIMPLE_BINARY=$S $S compile test/fixtures/repro/rel100_value_gaps/generic_struct_getter.spl --format=native --backend=cranelift -o build/getter_cl
file build/getter_cl     # ELF 64-bit LSB pie executable, ARM aarch64, dynamically linked
build/getter_cl          # get=0 sum=0 / fget=1.5
SIMPLE_LIB=src SIMPLE_BINARY=$S $S run test/fixtures/repro/rel100_value_gaps/generic_struct_getter.spl   # get=5 sum=12 / fget=1.5
```

The handover wrapper `bin/s2.sh` adds only a cache scope and a 6 GB memory scope to these. `--format=native` is needed: without it `compile` writes a file that is not executable (`file` says `data`).
