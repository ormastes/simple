# Self-hosted interpreter: a field write through `!` is refused

**Status:** OPEN (P2, the program stops with a message). **Date:** 2026-12-24

```simple
struct P:
    a: i64
struct N:
    o: P?
fn main() -> i64:
    var n = N(o: Some(P(a: 1)))
    n.o!.a = 9
    print "{n.o!.a}"
    0
```

Wanted: `9`. The interpreter of rc.78 stops: `Interpret error in build.recm.rec: assignment target not implemented at :0:0`. The message also has
no file and no line.

Measured on aarch64 Linux with a longer program, `test/fixtures/compiler/list_and_record_copy/rec.spl` (a write to an optional field of a copied record). The short form above has not been run.
rc.78 native and the JIT of the seed (e834f73b619) accept the write.

## Cause (read, not tested)

`src/compiler/70.backend/backend/interpreter_places.spl`: `assign_compound_place` takes the field `a`, rebuilds the record and stores it into
the place `n.o!` with `store_place`. That place is no variable and no field, so it goes back to `assign_compound_place`, which knows only a
field, an index and a dereference. The last `case _` refuses it.

## Repair (not started)

Store the new record into the place under `!` (`n.o`), wrapped as it was read. `o!` on an absent value stays the error it is.
The rule is written in `doc/05_design/compiler/memory/when_a_list_or_record_is_copied.md`. The gap has to close before a spec can compare
all lanes on this form.

## Closes when

On the self-hosted interpreter the short program above prints `9`, and `test/fixtures/compiler/list_and_record_copy/rec.spl` runs to its last line.

Near, not the same: `seed_interp_some_forceunwrap_field_write_not_place_2026-11-10` was the interpreter of the seed and is closed.
