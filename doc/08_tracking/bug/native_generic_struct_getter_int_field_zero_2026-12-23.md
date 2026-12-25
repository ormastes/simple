# A bare `T` field of a generic struct: raw word stored, tagged word read

**Status:** FIXED (2026-12-26; evidence: doc/08_tracking/evidence/bootstrap_verification_x86_64_2026-12-26.md)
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
- A field read off a base whose instance is not known (`for b in [Box(v: a), ..]`, `xs[i].v`) is a tagged `T` word. Review 26, D2: `t = t + b.v` in a loop gave 375 for 5 + 6 + 7 (46 before the struct change; f64 gave garbage), because the tagged sum was stored into the i64 slot and boxed again in the next round. A store into a slot with a scalar type now decodes the word (`lower_assign`, plain and compound). Review 32, R1: that decode left bool and char slots out, and a tagged false is not zero: `var f = true; f = xs[1].v; if not f: 1 else: 0` gave 0 for a false field (1 on base), and `for b in xs: f = b.v; if f: n = n + 1` counted 2 of `[true, false]`. Bool and char slots are decoded too (`mir_type_is_bool_or_char_v1`). Probed and right on both lanes without a further change: `if xs[1].v:`, `not b.v`, `b.v and x`, `x or b.v`, the field as a bool argument and as a bool return value, a u8 slot (`t = t + b.v`, 144 for 200 twice), an i32 slot, an f32 slot and a payload-free enum slot read by `match`. A char slot: `d = xs[1].v; if d == 'z'` is right; `for b in xs: d = b.v; if d == a: n = n + 1` with a char parameter `a` gives 0 natively for 1 (interpreter 1), and gives the same 0 with the sources of e8fe34b6523, so it is old and stays open here. Still open in this family: `if xs[1].v == a + 1` is a compile error (`operator overload for struct T`), fail closed.
- Prebuilt library archives: the object cache key holds the compiler image and source fingerprints (`driver_build/incremental.spl`), so objects of the old field form are not reused. An archive built by an older compiler (`libver/prebuilt.spl`) and linked with new code that shares a generic struct with it is not covered by that key and was not verified; such archives must be rebuilt with this compiler.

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
